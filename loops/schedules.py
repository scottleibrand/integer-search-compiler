"""CPU schedules for the validated modular loop. Keep the scalar emitter as fallback."""

def ifma(plan):
    """Return the header and call site. No ISA-specific code outside the guard."""
    s = plan.spec
    # v = a*low + b + (a*2^bits mod q)*high must fit in 52 bits.
    # Search all splits. A shift common to every row avoids re-splitting each x.
    def bound(b):
        return s.scale*((1<<b)-1)+s.bias+(max(plan.qs)-1)*((1<<(64-b))-1)
    bits = min(range(12,52),key=bound)
    if bound(bits)>=1<<52 or len(plan.rows)<16:
        return '', ''
    # With the upper reciprocal, a quotient one too large produces a
    # negative residue (not a power of two in the low uint32). Permit
    # this only if every actual target is far enough from the next multiple.
    upper = (plan.split<len(plan.rows) and
             bound(bits)*plan.qs[plan.split] <
             (plan.qs[plan.split]-max(s.shifts))*(1<<52))
    # The byte gather reads a four-byte word *ending* at a slot. Handle the
    # first row separately so the leading three bytes are always accessible.
    first = int(plan.index and plan.split>0)
    prefix = ''
    if first:
        prefix = f'''
        const uint64_t z=xs[i+j]%t[0].q;
        h |= 1u << lut[({s.scale}u*z+{s.bias}u)%t[0].q];'''
    hit = '''
      __m256i ix=_mm256_add_epi32(_mm512_cvtepi64_epi32(r),_mm256_set1_epi32(t[k].offset));'''
    if plan.index:
        hit += '''
      auto codes=_mm256_srli_epi32(_mm256_i32gather_epi32(
          reinterpret_cast<const int*>(lut),_mm256_sub_epi32(ix,_mm256_set1_epi32(3)),1),24);
      acc[j]=_mm256_or_si256(acc[j],_mm256_sllv_epi32(_mm256_set1_epi32(1),codes));'''
    else:
        hit += '''
      acc[j]=_mm256_or_si256(acc[j],_mm256_i32gather_epi32(
          reinterpret_cast<const int*>(lut),ix,4));'''
    tail = '''
      const auto ok=_mm512_testn_epi32_mask(r,_mm512_sub_epi32(r,_mm512_set1_epi32(1)));
      powers[j]=_mm512_mask_or_epi32(powers[j],ok,powers[j],r);'''
    def loop(lo,hi,collect):
        if lo==hi:return ''
        ceil=upper and collect==tail
        reduce = ('const auto r=_mm512_madd52lo_epu64(v,a,negq);' if ceil else
                  'const auto z=_mm512_sub_epi32(v,_mm512_mullo_epi32(a,q));\n      '
                  'const auto r=_mm512_min_epu32(z,_mm512_sub_epi32(z,q));')
        modulus = ('negq=_mm512_set1_epi64(-int64_t(t[k].q));' if ceil else
                   'q=_mm512_set1_epi64(t[k].q);')
        return f'''
  for(uint32_t k={lo};k<{hi};k++){{
    const auto {modulus}
    const auto factor=_mm512_set1_epi64(fold[k]);
    const auto inv=_mm512_set1_epi64((recip[k]>>12)+{int(ceil)});
    for(unsigned j=0;j<groups;j++){{
      const auto v=_mm512_madd52lo_epu64(low[j],high[j],factor);
      const auto a=_mm512_madd52hi_epu64(_mm512_setzero_si512(),v,inv);
      {reduce}{collect}
    }}
  }}'''
    guard='#if defined(__AVX512IFMA__) && defined(__AVX2__) && !defined(ISC_DISABLE_IFMA)'
    return f'''
{guard}
#include <immintrin.h>
// Each 64-bit lane holds v < 2^52 congruent to affine(x) mod q. With
// floor(2^52/q), a is exact or one low. The low word of z is in [0,2q),
// hence fits uint32_t. Its unsigned minimum with z-q is the remainder.
// On eligible power-of-two tails ceil(2^52/q) can instead be used:
// the proved gap precludes an overestimate at any target. Other residues
// either stay exact or become negative, with low word strictly above 2^31.
// Only the low 32 bits of each lane are consumed.
inline void scan_ifma_block(const uint64_t* xs,const Entry* t,const uint64_t* recip,
                            const Cell* lut,const uint32_t* fold,uint32_t* out){{
  constexpr unsigned groups=4;
  __m512i low[groups],high[groups],powers[groups];
  __m256i acc[groups];
  for(unsigned j=0;j<groups;j++){{
    const auto x=_mm512_loadu_si512(xs+8*j);
    high[j]=_mm512_srli_epi64(x,{bits});
    const auto l=_mm512_and_si512(x,_mm512_set1_epi64((1ull<<{bits})-1));
    low[j]=_mm512_madd52lo_epu64(_mm512_set1_epi64({s.bias}u),l,_mm512_set1_epi64({s.scale}u));
    acc[j]=_mm256_setzero_si256();
    powers[j]=_mm512_setzero_si512();
  }}{loop(first,plan.split,hit)}{loop(plan.split,len(plan.rows),tail)}
  for(unsigned j=0;j<groups;j++){{
    auto tail=_mm256_srli_epi32(_mm512_cvtepi64_epi32(powers[j]),{plan.start if plan.fast else 0});
    _mm256_storeu_si256(reinterpret_cast<__m256i*>(out+8*j),_mm256_or_si256(tail,acc[j]));
  }}
}}
#endif
''', f'''
{guard}
  if(n>=256){{
    uint32_t fold[scan_moduli];
    for(uint32_t k=0;k<scan_moduli;k++)
      fold[k]=((uint64_t({s.scale}u)<<{bits})%t[k].q);
    for(;n-i>=32;i+=32){{
      uint32_t masks[32];
      scan_ifma_block(xs+i,t,recip,lut,fold,masks);
      for(unsigned j=0;j<32;j++){{
        uint32_t h=masks[j];{prefix}
        h &= {s.mask}u;
        emit(i+j,h,std::popcount(h & valid[i+j])>={s.need});
      }}
    }}
  }}
#endif'''


def progression(plan):
    """Use the inverse image of each target along a verified arithmetic run."""
    s = plan.spec
    shifts = ','.join(str(t)+'u' for t in s.shifts)
    return f'''
#ifndef ISC_DISABLE_PROGRESSION
inline bool scan_regular(uint32_t n,const uint64_t* xs){{
  if(n<2048) return false;
  const bool down=xs[1]<xs[0];
  const uint64_t step=xs[1]-xs[0];
  for(uint32_t i=2;i<n;i++)
    if((xs[i]<xs[i-1])!=down || xs[i]-xs[i-1]!=step) return false;
  return true;
}}

// Compute the gcd and an inverse of d/g modulo q/g by extended Euclid.
// q < 2^31. The coefficient magnitudes are at most q, including the last.
inline uint32_t scan_inverse(uint32_t d,uint32_t q,uint32_t& g){{
  int64_t a=1,b=0;
  g=q;
  while(d){{
    const uint32_t k=g/d, next=g%d;
    const int64_t c=b-int64_t(k)*a;
    g=d; d=next; b=a; a=c;
  }}
  return uint32_t(b<0 ? b+q/g : b);
}}

template<class Emit>
void scan_progression(uint32_t n,const uint64_t* xs,const uint32_t* valid,
                      const Entry* t,Emit& emit){{
  constexpr uint64_t shifts[]={{{shifts}}};
  const bool down=xs[1]<xs[0];
  const uint64_t step=down ? xs[0]-xs[1] : xs[1]-xs[0];
  uint32_t masks[scan_block_size]={{}}, fixed=0;
  for(uint32_t k=0;k<scan_moduli;++k){{
    const uint32_t q=t[k].q;
    const uint32_t start=({s.scale}u*(xs[0]%q)+{s.bias}u)%q;
    uint32_t d=({s.scale}u*(step%q))%q;
    if(down && d) d=q-d;
    uint32_t g;
    const uint32_t inv=scan_inverse(d,q,g), period=q/g;
    for(unsigned j=0;j<{len(s.shifts)};j++){{
      const uint32_t diff=(uint64_t(shifts[j])+q-start)%q;
      if(diff%g) continue;
      if(period==1){{ fixed|=1u<<j; continue; }}
      const uint32_t first=uint64_t(diff/g)*inv%period;
      for(uint32_t i=first;i<n;i+=period) masks[i]|=1u<<j;
    }}
  }}
  for(uint32_t i=0;i<n;i++){{
    const uint32_t h=masks[i]|fixed;
    emit(i,h,std::popcount(h & valid[i])>={s.need});
  }}
}}
#endif
''', '''
#ifndef ISC_DISABLE_PROGRESSION
  if(scan_regular(n,xs)){
    scan_progression(n,xs,valid,t,emit);
    return;
  }
#endif'''
