// Fixed-family stream runtime. Compile alongside generated.hpp, embedded
// Metal source and guards come from the same compilation. One caller owns the buffers at a time.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <vector>
#include "native.hpp"

using namespace std;
using uint=uint32_t;
#include "generated.hpp"

using Words=vector<uint>;
enum Mode { CPU, SPLIT, REUSE, METAL, CHECK, N };
static const char* label[]={"cpu","split","reuse","metal","check"};
static double now(){
    return chrono::duration<double,milli>(chrono::steady_clock::now().time_since_epoch()).count();
}

struct DispatchFailure : runtime_error {
    DispatchFailure():runtime_error("Metal dispatch failed"){}
};

struct Engine {
    static constexpr size_t cells=STEPS==1 ? 1 : size_t(CASES)*STRIDE;
    Words work=Words(cells), result=Words(CASES), memo=Words(CASES), prev, jobs;
    Workers pool;
    size_t dirty=0;
    double setup=0;
    vector<Mode> modes={CPU};

#ifdef ISC_METAL
    id<MTLCommandQueue> queue=nil;
    id<MTLComputePipelineState> pipe=nil;
    id<MTLBuffer> data=nil, out=nil, scratch=nil;
    static constexpr uint lanes=STEPS==1?128:256;

    bool prepare(){
        auto device=metal_device();
        if(!device)return false;
        NSError* error=nil;
        auto s=[NSString stringWithUTF8String:shader];
        if(!s)return false;
        auto lib=[device newLibraryWithSource:s options:nil error:&error];
        if(!lib){NSLog(@"%@",error);return false;}
        pipe=[device newComputePipelineStateWithFunction:[lib newFunctionWithName:@"evaluate"] error:&error];
        if(!pipe || lanes>pipe.maxTotalThreadsPerThreadgroup)return false;
        queue=[device newCommandQueue];
        data=[device newBufferWithLength:size_t(WORDS)*4 options:MTLResourceStorageModeShared];
        out=[device newBufferWithLength:size_t(CASES)*4 options:MTLResourceStorageModeShared];
        scratch=[device newBufferWithLength:cells*4 options:MTLResourceStorageModeShared];
        return queue && data && out && scratch;
    }

    const uint* metal(const uint* a){
        @autoreleasepool {
            copy_n(a,WORDS,(uint*)data.contents);
            auto cmd=[queue commandBuffer];
            auto enc=[cmd computeCommandEncoder];
            if(!cmd || !enc)throw DispatchFailure();
            [enc setComputePipelineState:pipe];
            [enc setBuffer:data offset:0 atIndex:0];
            [enc setBuffer:out offset:0 atIndex:1];
            [enc setBuffer:scratch offset:0 atIndex:2];
            if constexpr(STEPS==1)
                [enc dispatchThreads:MTLSizeMake(CASES,1,1) threadsPerThreadgroup:MTLSizeMake(lanes,1,1)];
            else
                [enc dispatchThreadgroups:MTLSizeMake(CASES,1,1) threadsPerThreadgroup:MTLSizeMake(lanes,1,1)];
            [enc endEncoding];[cmd commit];[cmd waitUntilCompleted];
            if(cmd.status!=MTLCommandBufferStatusCompleted)throw DispatchFailure();
            return (const uint*)out.contents;
        }
    }
#endif

    explicit Engine(bool tune){
        if(HAS_SPLIT)modes.push_back(SPLIT);
        if(groups>1)modes.push_back(REUSE);
#ifdef ISC_METAL
        if(tune){
            double start=now();
            if(prepare())modes.push_back(METAL);
            else cerr<<"Metal unavailable, using CPU strategies only\n";
            setup=now()-start;
        }
#endif
    }

    const uint* run(Mode mode,const Words& input){
        const uint* a=input.data();
        if(!accepts(a,input.size()))throw range_error("input outside compiled family");
#ifdef ISC_METAL
        if(mode==METAL)return metal(a);
#endif
        auto dst=mode==REUSE?memo.data():result.data();
        auto state=work.data();
        if(mode==CHECK){
            for(uint i=0;i<CASES;++i)
                dst[i]=safe_case(i,a,state+(STEPS==1?0:i*STRIDE));
            return dst;
        }
        if(mode==REUSE){
            static_assert(groups==1 || groups==CASES);
            if(groups==1)throw logic_error("no case partition");
            jobs.clear();
            for(uint i=0;i<CASES;i++)
                if(prev.empty() || !same_group(i,a,prev.data()))jobs.push_back(i);
            dirty=jobs.size();
        }
        uint count=mode==REUSE?uint(jobs.size()):CASES;
        auto ids=jobs.data();
        uint workers=min(worker_count(),count);
        auto range=[=](size_t worker){
            for(uint j=count*worker/workers;j<count*(worker+1)/workers;++j){
                uint i=mode==REUSE?ids[j]:j;
                auto s=state+(STEPS==1?0:i*STRIDE);
                dst[i]=mode==CPU?plain_case(i,a,s):fast_case(i,a,s);
            }
        };
        pool.apply(workers,range);
        if(mode==REUSE)prev=input;
        return dst;
    }
};

// Use bulk stdio for the stream. On macOS the default cin buffer can
// process these large raw frames one byte at a time.
static bool readFrame(Words& w){
    size_t n=fread(w.data(),1,w.size()*4,stdin);
    if(ferror(stdin))throw runtime_error("input error");
    if(!n && feof(stdin))return false;
    if(n!=w.size()*4)throw runtime_error("partial input");
    return true;
}
#ifdef ISC_ROWS
// A row depends on input intervals and on strictly earlier rows of its case.
// Recompute conservatively, stopping propagation at identical complete rows.
static bool affected(uint row,const uint* a,const uint* prev,const uint* changed){
    for(uint k=rowOffsets[row];k<rowOffsets[row+1];++k){
        const uint* dep=rowReads+3*k;
        uint lo=dep[1],hi=dep[2];
        if(dep[0]){
            if(std::find(changed+lo,changed+hi,1u)!=changed+hi)return true;
        }else if(!std::equal(a+lo,a+hi,prev+lo))return true;
    }
    return false;
}

static int runRows(){
    Workers pool;
    // Every first-frame case fills all rows in dependency order before reuse.
    constexpr size_t cells=size_t(CASES)*STEPS*WIDTH;
    std::unique_ptr<uint[]> history(new uint[cells]);
    Words input(WORDS),prev(WORDS),jobs,answer(CASES);
    Words touched(CASES);
    uint64_t frames=0,cases=0,total=0;
    while(readFrame(input)){
        if(!accepts(input.data(),input.size()))throw range_error("input outside compiled family");
        jobs.clear();
        for(uint i=0;i<CASES;++i)
            if(!frames || !same_group(i,input.data(),prev.data()))jobs.push_back(i);
        uint count=uint(jobs.size()),workers=min(worker_count(),count);
        pool.apply(workers,[&](size_t worker){
            Words changed(STEPS),next(WIDTH);
            for(size_t j=count*worker/workers;j<count*(worker+1)/workers;++j){
                uint i=jobs[j];
                auto s=history.get()+size_t(i)*STEPS*WIDTH;
                touched[i]=0;
                for(uint t=0;t<STEPS;++t){
                    changed[t]=0;
                    if(frames && !affected(i*STEPS+t,input.data(),prev.data(),changed.data()))continue;
                    ++touched[i];
                    auto dest=s+t*WIDTH;
                    if(!frames){
                        row_segments<STEPS>(i,input.data(),t,s,dest);
                        continue;
                    }
                    row_segments<STEPS>(i,input.data(),t,s,next.data());
                    if(!std::equal(next.begin(),next.end(),dest)){
                        std::copy(next.begin(),next.end(),dest);
                        changed[t]=1;
                    }
                }
                answer[i]=s[STEPS*WIDTH-1];
            }
        });
        for(uint i:jobs)total+=touched[i];
        cases+=count;
        prev.swap(input);
        if(fwrite(answer.data(),4,CASES,stdout)!=CASES || fflush(stdout))throw runtime_error("output error");
        ++frames;
    }
    if(!frames)throw invalid_argument("no test frames");
    cerr<<"workers "<<worker_count()<<" rows "<<total<<" of "<<cases*STEPS
        <<" affected-case rows, history_bytes "<<cells*4<<"\n";
    return 0;
}
#endif

static bool readInput(istream& f, Words& w){
    if(f.peek()==EOF){
        if(f.bad())throw runtime_error("input error");
        return false;
    }
    if(!f.read((char*)w.data(),w.size()*4))throw runtime_error("partial input");
    return true;
}

static double median(vector<double> v){
    sort(v.begin(),v.end());
    return (v.at((v.size()-1)/2)+v.at(v.size()/2))/2;
}

static void verify(const Words& expected,const uint* r){
    if(!equal(expected.begin(),expected.end(),r))throw runtime_error("answer mismatch");
}

static constexpr size_t block=6;

static Mode train(Engine& e,const vector<Words>& examples){
    // Validate once on the first training item. In audit mode every subsequent
    // test item is independently evaluated outside the measured interval.
    Words ref(CASES);
    copy_n(e.run(CHECK,examples.front()),CASES,ref.begin());
    for(auto m:e.modes)verify(ref,e.run(m,examples.front()));
    vector<double> timing[N];
    e.prev.clear();
    for(size_t b=0;b<examples.size();b+=block){
        for(size_t k=0;k<e.modes.size();k++){
            auto m=e.modes[(k+b/block)%e.modes.size()];
            for(size_t j=b;j<min(examples.size(),b+block);j++){
                double t=now();
                e.run(m,examples[j]);
                timing[m].push_back(now()-t);
            }
        }
    }
    Mode selected=CPU;
    double best=1e30;
    for(auto m:e.modes){
        double cost=median(timing[m]);
        cerr<<"train "<<label[m]<<" "<<cost<<"\n";
        // Stay with the simpler path when the difference is small.
        if(cost<best*0.95){best=cost;selected=m;}
    }
    return selected;
}

static int execute(int argc,char** argv){
    if(argc!=3)throw invalid_argument("usage: adaptive run|audit|full number_of_training_frames < frames.bin");
#ifdef ISC_ROWS
    if(string(argv[1])=="rows" && string(argv[2])=="0")return runRows();
#endif
    bool audit=string(argv[1])=="audit", full=string(argv[1])=="full";
    if(!audit && !full && string(argv[1])!="run")throw invalid_argument("mode");
    int n=stoi(argv[2]);
    if(n<0 || n>1000 || (audit && !n) || (full && n))throw invalid_argument("training count");
    vector<Words> examples;
    for(int j=0;j<n;j++){
        examples.emplace_back(WORDS);
        if(!readFrame(examples.back()))throw runtime_error("missing training input");
    }
    double start=now();
    Engine engine(n>0);
    // A cold stream can share previous answers without a profiling pass.
    Mode selected=groups>1?REUSE:(HAS_SPLIT?SPLIT:CPU);
    if(n){
        try{selected=train(engine,examples);}
        catch(const DispatchFailure&){
            if(audit)throw;
            cerr<<"Metal dispatch failed during training, selecting among CPU strategies\n";
            erase(engine.modes,METAL);
            engine.prev.clear();
            selected=train(engine,examples);
        }
    }
    if(full)selected=HAS_SPLIT?SPLIT:CPU;
    cerr<<"workers "<<worker_count()<<" eligible";
    for(auto m:engine.modes)cerr<<" "<<label[m];
    cerr<<"\n";
    cerr<<"selected "<<label[selected]<<" setup_and_training_ms "<<now()-start
        <<" metal_setup_ms "<<engine.setup<<"\n";
    // Start the test stream with a cold case cache.
    engine.prev.clear();
    Words input(WORDS), expected(CASES);
    vector<double> times[N];
    vector<Mode> order=engine.modes;
    size_t count=0;
    if(audit){
        ifstream file("expected.bin",ios::binary);
        if(!file || !readInput(file,expected) || file.peek()!=EOF)throw runtime_error("expected.bin");
        verify(expected,engine.run(CHECK,examples.front()));
    }
    if(!audit){
        while(readFrame(input)){
            const uint* values;
            try{values=engine.run(selected,input);}
            catch(const DispatchFailure&){
                selected=groups>1?REUSE:(HAS_SPLIT?SPLIT:CPU);
                cerr<<"Metal dispatch failed, retrying on "<<label[selected]<<"\n";
                values=engine.run(selected,input);
            }
            if(fwrite(values,4,CASES,stdout)!=CASES || fflush(stdout))throw runtime_error("output error");
            ++count;
        }
    }else{
        // Keep reference work outside contiguous runs of each candidate.
        while(true){
            vector<Words> frames, answers;
            while(frames.size()<block && readFrame(input)){
                frames.push_back(input);
                double t=now();
                auto values=engine.run(CHECK,input);
                times[CHECK].push_back(now()-t);
                answers.emplace_back(values,values+CASES);
            }
            if(frames.empty())break;
            vector<size_t> dirty(frames.size());
            for(size_t k=0;k<order.size();k++){
                auto m=order[(count/block+k)%order.size()];
                for(size_t j=0;j<frames.size();++j){
                    double t=now();
                    auto r=engine.run(m,frames[j]);
                    times[m].push_back(now()-t);
                    verify(answers[j],r);
                    if(m==REUSE)dirty[j]=engine.dirty;
                }
            }
            for(size_t j=0;j<frames.size();++j){
                cerr<<"test "<<count;
                for(auto m:order)cerr<<" "<<label[m]<<"="<<times[m][count];
                cerr<<" check="<<times[CHECK][count]<<" dirty="<<dirty[j]<<"\n";
                ++count;
            }
        }
    }
    if(!count)throw invalid_argument("no test frames");
    if(audit){
        cerr<<"summary "<<count<<" "<<CASES<<" selected="<<label[selected];
        order.push_back(CHECK);
        for(auto m:order)cerr<<" "<<label[m]<<"="<<median(times[m]);
        cerr<<"\n";
    }
    return 0;
}

int main(int argc,char** argv){
    try{
#ifdef ISC_METAL
        @autoreleasepool {return execute(argc,argv);}
#else
        return execute(argc,argv);
#endif
    }catch(const exception& ex){
        cerr<<ex.what()<<"\n";
        return 1;
    }
}
