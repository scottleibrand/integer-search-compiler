// Generated from the scan specification.
#pragma once
#include <bit>
#include <stdint.h>
inline constexpr uint32_t scan_moduli=249u;
inline constexpr uint32_t scan_cells=995764u;
using Cell=uint8_t;
struct Entry { uint32_t q,inv,w[8],offset,bias; };
static_assert(sizeof(Entry)==48);
inline uint32_t eval_mask(uint64_t x,const Entry* t,const uint64_t* recip,const Cell* lut){
  uint32_t mask=0;

  for (uint32_t k=0;k<52;++k) {
    uint32_t q=t[k].q;
    uint32_t z=uint32_t(x-uint64_t((__uint128_t(x)*recip[k])>>64)*q);
    z=z>=q?z-q:z;
    uint32_t r=2u*z+1u; r=r>=q?r-q:r;
    mask |= 1u<<lut[t[k].offset+r];
  }

  for (uint32_t k=52;k<249;++k) {
    uint32_t q=t[k].q;
    uint32_t z=uint32_t(x-uint64_t((__uint128_t(x)*recip[k])>>64)*q);
    z=z>=q?z-q:z;
    uint32_t r=2u*z+1u; r=r>=q?r-q:r;
    mask |= ((r & (r-1u))==0u ? (r >> 1u) : 0u);
  }
  return mask & 65535u;
}
template<class Emit>
void cpu_scan(uint32_t n,const uint64_t* xs,const uint32_t* valid,const Entry* t,
              const uint64_t* recip,const Cell* lut,Emit emit){
  for(uint32_t i=0;i<n;i++){
    uint32_t h=eval_mask(xs[i],t,recip,lut);
    emit(i,h,std::popcount(h & valid[i])>=6);
  }
}
