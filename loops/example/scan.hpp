// Generated from the scan specification.
#pragma once
#include <bit>
#include <stdint.h>
inline constexpr int scan_need=6;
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
inline constexpr uint32_t scan_block_size=8192;

#if defined(__AVX512IFMA__) && defined(__AVX2__) && !defined(ISC_DISABLE_IFMA)
#include <immintrin.h>
// Each 64-bit lane holds v < 2^52 congruent to affine(x) mod q. With
// floor(2^52/q), a is exact or one low. The low word of z is in [0,2q),
// hence fits uint32_t. Its unsigned minimum with z-q is the remainder.
// On eligible power-of-two tails ceil(2^52/q) can instead be used:
// the proved gap precludes an overestimate at any target. Other residues
// either stay exact or become negative, with low word strictly above 2^31.
// Only the low 32 bits of each lane are consumed.
inline void scan_ifma_block(const uint64_t* xs,const Entry* t,const uint64_t* recip,
                            const Cell* lut,const uint32_t* fold,uint32_t* out){
  constexpr unsigned groups=4;
  __m512i low[groups],high[groups],powers[groups];
  __m256i acc[groups];
  for(unsigned j=0;j<groups;j++){
    const auto x=_mm512_loadu_si512(xs+8*j);
    high[j]=_mm512_srli_epi64(x,42);
    const auto l=_mm512_and_si512(x,_mm512_set1_epi64((1ull<<42)-1));
    low[j]=_mm512_madd52lo_epu64(_mm512_set1_epi64(1u),l,_mm512_set1_epi64(2u));
    acc[j]=_mm256_setzero_si256();
    powers[j]=_mm512_setzero_si512();
  }
  for(uint32_t k=1;k<52;k++){
    const auto q=_mm512_set1_epi64(t[k].q);
    const auto factor=_mm512_set1_epi64(fold[k]);
    const auto inv=_mm512_set1_epi64((recip[k]>>12)+0);
    for(unsigned j=0;j<groups;j++){
      const auto v=_mm512_madd52lo_epu64(low[j],high[j],factor);
      const auto a=_mm512_madd52hi_epu64(_mm512_setzero_si512(),v,inv);
      const auto z=_mm512_sub_epi32(v,_mm512_mullo_epi32(a,q));
      const auto r=_mm512_min_epu32(z,_mm512_sub_epi32(z,q));
      __m256i ix=_mm256_add_epi32(_mm512_cvtepi64_epi32(r),_mm256_set1_epi32(t[k].offset));
      auto codes=_mm256_srli_epi32(_mm256_i32gather_epi32(
          reinterpret_cast<const int*>(lut),_mm256_sub_epi32(ix,_mm256_set1_epi32(3)),1),24);
      acc[j]=_mm256_or_si256(acc[j],_mm256_sllv_epi32(_mm256_set1_epi32(1),codes));
    }
  }
  for(uint32_t k=52;k<249;k++){
    const auto negq=_mm512_set1_epi64(-int64_t(t[k].q));
    const auto factor=_mm512_set1_epi64(fold[k]);
    const auto inv=_mm512_set1_epi64((recip[k]>>12)+1);
    for(unsigned j=0;j<groups;j++){
      const auto v=_mm512_madd52lo_epu64(low[j],high[j],factor);
      const auto a=_mm512_madd52hi_epu64(_mm512_setzero_si512(),v,inv);
      const auto r=_mm512_madd52lo_epu64(v,a,negq);
      const auto ok=_mm512_testn_epi32_mask(r,_mm512_sub_epi32(r,_mm512_set1_epi32(1)));
      powers[j]=_mm512_mask_or_epi32(powers[j],ok,powers[j],r);
    }
  }
  for(unsigned j=0;j<groups;j++){
    auto tail=_mm256_srli_epi32(_mm512_cvtepi64_epi32(powers[j]),1);
    _mm256_storeu_si256(reinterpret_cast<__m256i*>(out+8*j),_mm256_or_si256(tail,acc[j]));
  }
}
#endif

#ifndef ISC_DISABLE_PROGRESSION
inline bool scan_regular(uint32_t n,const uint64_t* xs){
  if(n<2048) return false;
  const bool down=xs[1]<xs[0];
  const uint64_t step=xs[1]-xs[0];
  for(uint32_t i=2;i<n;i++)
    if((xs[i]<xs[i-1])!=down || xs[i]-xs[i-1]!=step) return false;
  return true;
}

// Compute the gcd and an inverse of d/g modulo q/g by extended Euclid.
// q < 2^31. The coefficient magnitudes are at most q, including the last.
inline uint32_t scan_inverse(uint32_t d,uint32_t q,uint32_t& g){
  int64_t a=1,b=0;
  g=q;
  while(d){
    const uint32_t k=g/d, next=g%d;
    const int64_t c=b-int64_t(k)*a;
    g=d; d=next; b=a; a=c;
  }
  return uint32_t(b<0 ? b+q/g : b);
}

template<class Emit>
void scan_progression(uint32_t n,const uint64_t* xs,const uint32_t* valid,
                      const Entry* t,Emit& emit){
  constexpr uint64_t shifts[]={2u,4u,8u,16u,32u,64u,128u,256u,512u,1024u,2048u,4096u,8192u,16384u,32768u,65536u};
  const bool down=xs[1]<xs[0];
  const uint64_t step=down ? xs[0]-xs[1] : xs[1]-xs[0];
  uint32_t masks[scan_block_size]={}, fixed=0;
  for(uint32_t k=0;k<scan_moduli;++k){
    const uint32_t q=t[k].q;
    const uint32_t start=(2u*(xs[0]%q)+1u)%q;
    uint32_t d=(2u*(step%q))%q;
    if(down && d) d=q-d;
    uint32_t g;
    const uint32_t inv=scan_inverse(d,q,g), period=q/g;
    for(unsigned j=0;j<16;j++){
      const uint32_t diff=(uint64_t(shifts[j])+q-start)%q;
      if(diff%g) continue;
      if(period==1){ fixed|=1u<<j; continue; }
      const uint32_t first=uint64_t(diff/g)*inv%period;
      for(uint32_t i=first;i<n;i+=period) masks[i]|=1u<<j;
    }
  }
  for(uint32_t i=0;i<n;i++){
    const uint32_t h=masks[i]|fixed;
    emit(i,h,std::popcount(h & valid[i])>=6);
  }
}
#endif

template<class Emit>
void scan_block(uint32_t n,const uint64_t* xs,const uint32_t* valid,const Entry* t,
              const uint64_t* recip,const Cell* lut,Emit emit){
#ifndef ISC_DISABLE_PROGRESSION
  if(scan_regular(n,xs)){
    scan_progression(n,xs,valid,t,emit);
    return;
  }
#endif
  uint32_t i=0;
#if defined(__AVX512IFMA__) && defined(__AVX2__) && !defined(ISC_DISABLE_IFMA)
  if(n>=256){
    uint32_t fold[scan_moduli];
    for(uint32_t k=0;k<scan_moduli;k++)
      fold[k]=((uint64_t(2u)<<42)%t[k].q);
    for(;n-i>=32;i+=32){
      uint32_t masks[32];
      scan_ifma_block(xs+i,t,recip,lut,fold,masks);
      for(unsigned j=0;j<32;j++){
        uint32_t h=masks[j];
        const uint64_t z=xs[i+j]%t[0].q;
        h |= 1u << lut[(2u*z+1u)%t[0].q];
        h &= 65535u;
        emit(i+j,h,std::popcount(h & valid[i+j])>=6);
      }
    }
  }
#endif
  for(;i<n;i++){
    uint32_t h=eval_mask(xs[i],t,recip,lut);
    emit(i,h,std::popcount(h & valid[i])>=6);
  }
}
// An irregular block does not disable sieving elsewhere in the batch.
template<class Emit>
void cpu_scan(uint32_t n,const uint64_t* xs,const uint32_t* valid,const Entry* t,
              const uint64_t* recip,const Cell* lut,Emit emit){
  for(uint32_t base=0;base<n;){
    const auto len=n-base<scan_block_size?n-base:scan_block_size;
    scan_block(len,xs+base,valid+base,t,recip,lut,
               [&](uint32_t i,uint32_t h,bool pass){ emit(base+i,h,pass); });
    base+=len;
  }
}
