#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include "native.hpp"
using namespace std;
using uint=uint32_t;
#include "baselines.hpp"
#include "generated.hpp"
static vector<uint> readFile(const char *path,uint n){
    ifstream fin(path,ios::binary);
    vector<uint> data(n);
    fin.read((char*)data.data(),n*4);
    assert(fin && fin.peek()==EOF);
    return data;
}
static double now(){return chrono::duration<double,milli>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(int argc,char**argv){ISC_POOL{
    assert(argc==3);
    uint workers=atoi(argv[1]),repeats=atoi(argv[2]);
    assert(workers>0&&workers<=16&&repeats>=3);
    double start=now();
    auto input=readFile("data.bin",WORDS),expected=readFile("expected.bin",CASES);
    auto a=input.data();
    constexpr size_t refSize=STEPS==1?1:CASES*STEPS*WIDTH;
    constexpr size_t cells=STEPS==1?1:CASES*STRIDE;
    vector<uint> refSpace(refSize),verified(cells),baseline(CASES),compiled(CASES);
    auto ref=refSpace.data(),check=verified.data(),native=baseline.data(),gen=compiled.data();
    // One deterministic checked replay proves the finite arithmetic and indexing
    // preconditions for these same input words. Bind immutable copies to Metal.
    start=now();
    for(uint i=0;i<CASES;i++){
        uint* w=check+(STEPS==1?0:i*STRIDE);
        auto got=safe_case(i,a,w);
        assert(got==expected[i]);
        assert(CONTROL(i,a,ref+(STEPS==1?0:i*STEPS*WIDTH))==got);
    }
    auto checkState=[&](const uint* w){
        if constexpr(STEPS>1){
            for(uint i=0;i<CASES;i++)for(uint t=STEPS-DEPTH;t<STEPS;t++)
                for(uint c=0;c<WIDTH;c++)
                    assert(w[i*STRIDE+(t%DEPTH)*WIDTH+c]==ref[(i*STEPS+t)*WIDTH+c]);
        }
    };
    checkState(check);
    cout<<"required_rows "<<(maxLag+1)<<endl;
    cout<<"preflight_ms "<<now()-start<<" cells "<<cells<<endl;
    start=now();
    Workers pool;
    vector<int> modes={0,1};
    uint *metalOut=nullptr, *metalState=nullptr;
    const char* name="CPU";
#ifdef ISC_METAL
    auto device=metal_device();
    NSError* error=nil;
    auto src=[NSString stringWithContentsOfFile:@"generated.metal" encoding:NSUTF8StringEncoding error:&error];
    auto lib=src?[device newLibraryWithSource:src options:nil error:&error]:nil;
    auto fn=[lib newFunctionWithName:@"evaluate"];
    auto pipe=fn?[device newComputePipelineStateWithFunction:fn error:&error]:nil;
    if(device && !pipe && error)NSLog(@"%@",error);
    auto queue=[device newCommandQueue];
    auto data=[device newBufferWithBytes:a length:size_t(WORDS)*4 options:MTLResourceStorageModeShared];
    auto out=[device newBufferWithLength:size_t(CASES)*4 options:MTLResourceStorageModeShared];
    auto scratch=[device newBufferWithLength:cells*4 options:MTLResourceStorageModeShared];
    uint lanes=(STEPS==1?128:256);
    if(pipe && queue && data && out && scratch && lanes<=pipe.maxTotalThreadsPerThreadgroup){
        metalOut=(uint*)out.contents;
        metalState=(uint*)scratch.contents;
        name=device.name.UTF8String;
        modes.push_back(2);
    }
#endif
    if constexpr(STEPS>1)modes.insert(modes.end(),{3,4,5});
    cout<<"device "<<name<<" workers "<<workers<<" gpu_setup_ms "<<now()-start<<endl;
    const int variants=int(modes.size());
    for(int rep=-1;rep<int(repeats);++rep){
        for(int k=0;k<variants;k++){ISC_POOL{
            int mode=modes[(k+rep+1)%variants];
            auto result=mode==0?native:mode==2?metalOut:gen;
            fill_n(result,CASES,UINT32_MAX);
            double wall=now();
            if(mode!=2){
                pool.apply(workers,[=](size_t j){
                    for(uint i=CASES*j/workers;i<CASES*(j+1)/workers;++i){
                        auto* ptr=check+(STEPS==1?0:i*STRIDE);
                        switch(mode){
                        case 0:result[i]=CONTROL(i,a,ref+(STEPS==1?0:i*STEPS*WIDTH));break;
                        case 1:result[i]=fast_case(i,a,ptr);break;
                        case 3:result[i]=charge_matched<false>(i,a,ptr,DEPTH);break;
                        case 4:result[i]=plain_case(i,a,ptr);break;
                        case 5:result[i]=charge_matched<true>(i,a,ptr,DEPTH);break;
                        }
                    }
                });
            }
#ifdef ISC_METAL
            else{
                auto cmd=[queue commandBuffer];auto enc=[cmd computeCommandEncoder];
                [enc setComputePipelineState:pipe];
                [enc setBuffer:data offset:0 atIndex:0];[enc setBuffer:out offset:0 atIndex:1];
                [enc setBuffer:scratch offset:0 atIndex:2];
                if constexpr(STEPS==1)
                    [enc dispatchThreads:MTLSizeMake(CASES,1,1) threadsPerThreadgroup:MTLSizeMake(lanes,1,1)];
                else
                    [enc dispatchThreadgroups:MTLSizeMake(CASES,1,1) threadsPerThreadgroup:MTLSizeMake(lanes,1,1)];
                [enc endEncoding];[cmd commit];[cmd waitUntilCompleted];
                if(cmd.status!=MTLCommandBufferStatusCompleted){NSLog(@"%@",cmd.error);return 5;}
            }
#endif
            double ms=now()-wall;
            assert(equal(expected.begin(),expected.end(),result));
            if(rep<0&&mode!=0)checkState(mode==2?metalState:check);
            if(rep>=0)cout<<"time "<<rep<<" "<<mode<<" "<<ms<<endl;
        }}
    }
    cout<<"matched "<<CASES<<" answers; staged comparisons "<<(STEPS==1?0:cells)<<endl;
}}
