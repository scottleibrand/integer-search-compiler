// Shared device discovery and CPU dispatch. CPU scheduling never needs a GPU.
#pragma once
#include <algorithm>
#include <cstdlib>
#include <thread>
#include <string_view>
#include <vector>
#ifdef ISC_DISPATCH
#include <dispatch/dispatch.h>
#else
#include <condition_variable>
#include <functional>
#include <mutex>
#endif
#ifdef ISC_METAL
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#define ISC_POOL @autoreleasepool
inline id<MTLDevice> metal_device() {
    const char* off=std::getenv("ISC_DISABLE_METAL");
    if(off && std::string_view(off)=="1")return nil;
    return MTLCreateSystemDefaultDevice();
}
#else
#define ISC_POOL
#endif

// One owner, synchronous calls, persistent helpers. Run partition zero on the
// calling thread on portable builds. Empty or single jobs need no wakeups.
class Workers {
#ifndef ISC_DISPATCH
    std::mutex lock;
    std::condition_variable ready, done;
    std::vector<std::thread> helpers;
    std::function<void(size_t)> task;
    size_t active=0, epoch=0, remaining=0;
    bool stop=false;
    void helper(size_t i,size_t seen){
        std::unique_lock<std::mutex> guard(lock);
        for(;;){
            ready.wait(guard,[&]{return stop || epoch!=seen;});
            if(stop)return;
            seen=epoch;
            if(i>=active)continue;
            guard.unlock();
            task(i);
            guard.lock();
            if(!--remaining)done.notify_one();
        }
    }
public:
    ~Workers(){
        {
            std::lock_guard<std::mutex> guard(lock);
            stop=true;
        }
        ready.notify_all();
        for(auto& th:helpers)th.join();
    }
#endif
public:
    template<class F> void apply(size_t n,F fn){
        if(!n)return;
        if(n==1){fn(0);return;}
#ifdef ISC_DISPATCH
        dispatch_apply_f(n,dispatch_get_global_queue(QOS_CLASS_USER_INITIATED,0),&fn,
                         [](void* p,size_t j){(*static_cast<F*>(p))(j);});
#else
        std::unique_lock<std::mutex> guard(lock);
        while(helpers.size()+1<n)
            helpers.emplace_back(&Workers::helper,this,helpers.size()+1,epoch);
        task=fn;
        active=n;
        remaining=n-1;
        ++epoch;
        guard.unlock();
        ready.notify_all();
        fn(0);
        guard.lock();
        done.wait(guard,[&]{return remaining==0;});
        task={};
#endif
    }
};

inline unsigned worker_count(){
    static unsigned n=[]{
        unsigned count=std::clamp(std::thread::hardware_concurrency(),1u,10u);
        if(const char* requested=std::getenv("ISC_WORKERS")){
            char* end=nullptr;
            long value=std::strtol(requested,&end,10);
            if(end!=requested && !*end && value>=1 && value<=64)count=unsigned(value);
        }
        return count;
    }();
    return n;
}
