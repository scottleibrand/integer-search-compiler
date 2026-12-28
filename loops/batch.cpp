// Batch transport for one compiled scan. The binary runs in the emitted directory.
// stdin: repeating <uint64 x, uint32 valid>. stdout: one packed uint32 per input.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include "scan.hpp"
#if defined(ISC_OPENCL_HOST)
#define CL_TARGET_OPENCL_VERSION 120
#ifdef __APPLE__
#define CL_SILENCE_DEPRECATION
#include <OpenCL/opencl.h>
#else
#include <CL/cl.h>
#endif
#elif defined(ISC_HIP)
#include <hip/hip_runtime.h>
#define ISC_DEVICE
#define RT(name) hip##name
#elif defined(ISC_CUDA)
#include <cuda_runtime.h>
#define ISC_DEVICE
#define RT(name) cuda##name
#endif
#if defined(ISC_DEVICE) || defined(ISC_EMULATE)
#include "scan_gpu.h"
#endif

using namespace std;
static constexpr uint32_t capacity=65536;
template<class T>
void read_table(ifstream& file,vector<T>& data){
    if(!file.read(reinterpret_cast<char*>(data.data()),sizeof(T)*data.size()))
        throw runtime_error("missing or truncated scan table");
}
#if defined(ISC_OPENCL_HOST) || defined(ISC_DEVICE)
static void check(int status){
    if(status)throw runtime_error("device error "+to_string(status));
}
#endif
int execute(bool& started){
    if constexpr(std::endian::native!=std::endian::little)throw runtime_error("requires little endian");
    ifstream f("table.bin",ios::binary);
    vector<Entry> rows(scan_moduli);
    vector<uint64_t> inv(scan_moduli),xs(capacity);
    vector<Cell> lut(scan_cells);
    vector<uint32_t> valid(capacity),out(capacity);
    read_table(f,rows);read_table(f,inv);read_table(f,lut);
    if(f.peek()!=EOF)throw runtime_error("unexpected table size");
    vector<uint32_t> input(capacity*3);
#ifdef ISC_OPENCL_HOST
    cl_uint np=0;
    if(clGetPlatformIDs(0,nullptr,&np)!=CL_SUCCESS || !np)return 77;
    vector<cl_platform_id> platforms(np);
    check(clGetPlatformIDs(np,platforms.data(),nullptr));
    cl_device_id device=nullptr;
    for(auto p:platforms){
        cl_device_id candidate;
        if(clGetDeviceIDs(p,CL_DEVICE_TYPE_GPU,1,&candidate,nullptr)==CL_SUCCESS){
            device=candidate;
            break;
        }
    }
    if(!device)return 77;
    cl_int status;
    auto context=clCreateContext(nullptr,1,&device,nullptr,nullptr,&status);check(status);
    auto queue=clCreateCommandQueue(context,device,0,&status);check(status);
    ifstream code("scan_gpu.h");
    if(!code)throw runtime_error("missing kernel");
    string src((istreambuf_iterator<char>(code)),{});
    const char* text=src.c_str();
    auto program=clCreateProgramWithSource(context,1,&text,nullptr,&status);check(status);
    status=clBuildProgram(program,1,&device,"-DISC_OPENCL=1",nullptr,nullptr);
    if(status!=CL_SUCCESS){
        size_t n=0;
        clGetProgramBuildInfo(program,device,CL_PROGRAM_BUILD_LOG,0,nullptr,&n);
        vector<char> log(n+1,0);
        clGetProgramBuildInfo(program,device,CL_PROGRAM_BUILD_LOG,n,log.data(),nullptr);
        cerr<<log.data()<<endl;
        check(status);
    }
    auto kernel=clCreateKernel(program,"evaluate_batch",&status);check(status);
    auto buffer=[&](int i,auto& a,cl_mem_flags flags,bool copy=false){
        auto b=clCreateBuffer(context,flags|(copy?CL_MEM_COPY_HOST_PTR:0),
                              sizeof(a[0])*a.size(),copy?a.data():nullptr,&status);
        check(status);check(clSetKernelArg(kernel,i,sizeof(b),&b));
        return b;
    };
    auto dx=buffer(0,xs,CL_MEM_READ_ONLY),dv=buffer(1,valid,CL_MEM_READ_ONLY);
    auto dt=buffer(2,rows,CL_MEM_READ_ONLY,true),dl=buffer(3,lut,CL_MEM_READ_ONLY,true);
    auto dout=buffer(4,out,CL_MEM_WRITE_ONLY);
#elif defined(ISC_DEVICE)
    int devices=0;
    if(RT(GetDeviceCount)(&devices)!=0 || !devices)return 77;
    auto buffer=[](auto& a,bool copy=false){
        auto b=a.data();
        size_t bytes=sizeof(a[0])*a.size();
        check(RT(Malloc)(reinterpret_cast<void**>(&b),bytes));
        if(copy)check(RT(Memcpy)(b,a.data(),bytes,RT(MemcpyHostToDevice)));
        return b;
    };
    auto dx=buffer(xs);
    auto dv=buffer(valid);
    auto dt=buffer(rows,true);
    auto dl=buffer(lut,true);
    auto dout=buffer(out);
#endif
    started=true;
    for(;;){
        size_t bytes=fread(input.data(),1,input.size()*4,stdin);
        if(ferror(stdin) || bytes%12)throw runtime_error("invalid input batch");
        uint32_t n=uint32_t(bytes/12);
        if(!n)break;
        for(uint32_t i=0;i<n;i++){
            xs[i]=uint64_t(input[i*3])|(uint64_t(input[i*3+1])<<32);
            valid[i]=input[i*3+2];
        }
#ifdef ISC_OPENCL_HOST
        check(clEnqueueWriteBuffer(queue,dx,CL_FALSE,0,8*n,xs.data(),0,nullptr,nullptr));
        check(clEnqueueWriteBuffer(queue,dv,CL_FALSE,0,4*n,valid.data(),0,nullptr,nullptr));
        check(clSetKernelArg(kernel,5,sizeof(n),&n));
        size_t count=n;
        check(clEnqueueNDRangeKernel(queue,kernel,1,nullptr,&count,nullptr,0,nullptr,nullptr));
        check(clEnqueueReadBuffer(queue,dout,CL_TRUE,0,4*n,out.data(),0,nullptr,nullptr));
#elif defined(ISC_DEVICE)
        check(RT(Memcpy)(dx,xs.data(),8*n,RT(MemcpyHostToDevice)));
        check(RT(Memcpy)(dv,valid.data(),4*n,RT(MemcpyHostToDevice)));
        evaluate_batch<<<(n+255)/256,256>>>(dx,dv,dt,dl,dout,n);
        check(RT(GetLastError)());
        check(RT(Memcpy)(out.data(),dout,4*n,RT(MemcpyDeviceToHost)));
#elif defined(ISC_EMULATE)
        for(uint32_t i=0;i<n;++i)
            evaluate_batch(xs.data(),valid.data(),rows.data(),lut.data(),out.data(),n,i);
#else
        cpu_scan(n,xs.data(),valid.data(),rows.data(),inv.data(),lut.data(),
                 [&](uint32_t i,uint32_t h,bool p){out[i]=h|(uint32_t(p)<<31);});
#endif
        if(fwrite(out.data(),4,n,stdout)!=n)throw runtime_error("output error");
    }
#ifdef ISC_OPENCL_HOST
    for(auto b:{dx,dv,dt,dl,dout})clReleaseMemObject(b);
    clReleaseKernel(kernel);clReleaseProgram(program);
    clReleaseCommandQueue(queue);clReleaseContext(context);
#elif defined(ISC_DEVICE)
    check(RT(Free)(dx));check(RT(Free)(dv));check(RT(Free)(dt));check(RT(Free)(dl));check(RT(Free)(dout));
#endif
    if(fflush(stdout))throw runtime_error("output error");
    return 0;
}
int main(){
    bool started=false;
    try{return execute(started);}
    catch(const exception& e){
        cerr<<e.what()<<'\n';
#if defined(ISC_OPENCL_HOST) || defined(ISC_DEVICE)
        if(!started)return 77;
#endif
        return 1;
    }
}
