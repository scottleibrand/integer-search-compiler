#include <metal_stdlib>
using namespace metal;
typedef uchar Cell;
struct Entry { uint q,inv,w[8],offset,bias; };
inline uint mask_of(uint2 v,constant Entry *t,device const Cell *lut,uint lane,uint stride){
  uint b3=(v[0]>>24u)&255u;
  uint b4=(v[1]>>0u)&255u;
  uint b5=(v[1]>>8u)&255u;
  uint b6=(v[1]>>16u)&255u;
  uint b7=(v[1]>>24u)&255u;
  uint low=2u*(v[0]&16777215u)+1u;
  uint mask=0;

  for(uint k=0u+lane;k<52u;k+=stride){
    uint q=t[k].q;
    uint a=low + b3*t[k].w[3] + b4*t[k].w[4] + b5*t[k].w[5] + b6*t[k].w[6] + b7*t[k].w[7];
    uint r=a-mulhi(a,t[k].inv)*q;
    r=r>=q?r-q:r;
    mask |= 1u<<lut[t[k].offset+r];
  }

  for(uint k=52u+lane;k<249u;k+=stride){
    uint q=t[k].q;
    uint a=low + b3*t[k].w[3] + b4*t[k].w[4] + b5*t[k].w[5] + b6*t[k].w[6] + b7*t[k].w[7];
    uint r=a-mulhi(a,t[k].inv)*q;
    r=r>=q?r-q:r;
    mask |= ((r & (r-1u))==0u ? (r >> 1u) : 0u);
  }
  return mask & 65535u;
}
inline uint mask_one(uint2 v,constant Entry *t,device const Cell *lut,uint lane,uint stride){
  uint b3=(v[0]>>24u)&255u;
  uint b4=(v[1]>>0u)&255u;
  uint b5=(v[1]>>8u)&255u;
  uint b6=(v[1]>>16u)&255u;
  uint b7=(v[1]>>24u)&255u;
  uint low=2u*(v[0]&16777215u)+1u;
  uint mask=0;
  #pragma unroll 8
  for(uint k=0u+lane;k<52u;k+=stride){
    uint q=t[k].q;
    uint a=low + b3*t[k].w[3] + b4*t[k].w[4] + b5*t[k].w[5] + b6*t[k].w[6] + b7*t[k].w[7];
    uint r=a-mulhi(a,t[k].inv)*q;
    r=r>=q?r-q:r;
    mask |= 1u<<lut[t[k].offset+r];
  }
  #pragma unroll 8
  for(uint k=52u+lane;k<249u;k+=stride){
    uint q=t[k].q;
    uint a=low + b3*t[k].w[3] + b4*t[k].w[4] + b5*t[k].w[5] + b6*t[k].w[6] + b7*t[k].w[7];
    uint r=a-mulhi(a,t[k].inv)*q;
    r=r>=q?r-q:r;
    mask |= ((r & (r-1u))==0u ? (r >> 1u) : 0u);
  }
  return mask & 65535u;
}
#define ARGS device const uint2* xs [[buffer(0)]], constant Entry* t [[buffer(1)]], device const Cell* lut [[buffer(2)]], device uint* out [[buffer(3)]], device const uint* valid [[buffer(4)]], uint i [[thread_position_in_grid]]
inline uint pack_result(uint h,uint valid){return h | (uint(popcount(h&valid)>=6u)<<31);}
kernel void generated(ARGS){out[i]=pack_result(mask_one(xs[i],t,lut,0,1),valid[i]);}
kernel void collective(ARGS,uint lane [[thread_index_in_simdgroup]],uint width [[threads_per_simdgroup]]){
  uint j=i/width;
  uint h=simd_or(mask_of(xs[j],t,lut,lane,width));
  if(lane==0) out[j]=pack_result(h,valid[j]);
}
