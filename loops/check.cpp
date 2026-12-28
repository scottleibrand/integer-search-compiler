// The expected masks here come from a direct Python loop with unbounded integers.
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <vector>
#include "native.hpp"
#include "scan.hpp"
using namespace std;
template<class T> vector<T> read_array(ifstream& input,size_t n){
    vector<T> a(n);
    input.read(reinterpret_cast<char*>(a.data()),n*sizeof(T));assert(input);
    return a;
}
int main(){
    ifstream spec("cases.bin",ios::binary),table("table.bin",ios::binary);
    auto dims=read_array<uint32_t>(spec,3);
    auto n=dims[0];
    auto xs=read_array<uint64_t>(spec,n);
    auto valid=read_array<uint32_t>(spec,n);
    auto expected=read_array<uint32_t>(spec,n);
    auto t=read_array<Entry>(table,dims[1]);
    auto inv=read_array<uint64_t>(table,dims[1]);
    auto lut=read_array<Cell>(table,dims[2]);
    assert(spec.peek()==EOF&&table.peek()==EOF);
    unsigned count=0;
    cpu_scan(n,xs.data(),valid.data(),t.data(),inv.data(),lut.data(),
        [&](unsigned i,unsigned bits,bool pass){
            assert(i==count++ && (bits|(uint32_t(pass)<<31))==expected[i]);
        });
    assert(count==n);
#ifdef ISC_METAL
    @autoreleasepool {
        auto d=metal_device();
        if(!d)return 77;
        auto q=[d newCommandQueue];
        if(!q)return 77;
        NSError* err=nil;
        auto source=[NSString stringWithContentsOfFile:@"scan.metal" encoding:NSUTF8StringEncoding error:&err];
        auto lib=[d newLibraryWithSource:source options:nil error:&err];
        if(!lib){NSLog(@"%@",err);return 2;}
        auto buf=[&](const auto& a){
            return [d newBufferWithBytes:a.data() length:a.size()*sizeof(a[0]) options:MTLResourceStorageModeShared];
        };
        auto in=buf(xs),params=buf(t),lookup=buf(lut),masks=buf(valid);
        for(int group=0;group<2;group++){
            auto out=[d newBufferWithLength:n*4 options:MTLResourceStorageModeShared];
            auto fn=[lib newFunctionWithName:group?@"collective":@"generated"];
            auto pipeline=[d newComputePipelineStateWithFunction:fn error:&err];assert(pipeline);
            auto cmd=[q commandBuffer];auto enc=[cmd computeCommandEncoder];
            [enc setComputePipelineState:pipeline];
            [enc setBuffer:in offset:0 atIndex:0];[enc setBuffer:params offset:0 atIndex:1];
            [enc setBuffer:lookup offset:0 atIndex:2];[enc setBuffer:out offset:0 atIndex:3];
            [enc setBuffer:masks offset:0 atIndex:4];
            NSUInteger stride=group?pipeline.threadExecutionWidth:1;
            [enc dispatchThreads:MTLSizeMake(n*stride,1,1) threadsPerThreadgroup:MTLSizeMake(128,1,1)];
            [enc endEncoding];[cmd commit];[cmd waitUntilCompleted];
            assert(cmd.status==MTLCommandBufferStatusCompleted);
            for(unsigned i=0;i<n;i++)assert(((uint32_t*)out.contents)[i]==expected[i]);
        }
    }
#else
    return 77; // all CPU checks completed, Metal absent
#endif
}
