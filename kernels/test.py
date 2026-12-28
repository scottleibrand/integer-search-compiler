"""Cross-check a different recurrence and validate the two CLI paths."""
import random
import subprocess
import sys
from array import array
from pathlib import Path
from tempfile import TemporaryDirectory

from compiler import Grid, emit, emit_source

root = Path(__file__).resolve().parent


def other(i, a, t, c, prior):
    if t == 0:
        return a[i]
    k = 64 + 5*(14*i+t-1)
    left = prior(t-1, min(63, c+a[k]))
    cost = a[k+1]
    if c < cost:
        return left
    right = prior(t//2, min(63, c-cost+a[k+2])) + a[k+3]
    return min(left+a[k+4], right)


harness = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <stdexcept>
#include <vector>
using namespace std;
using uint=uint32_t;
#include "generated.hpp"
template<class F> void rejects(F f){
    try { f(); } catch(const range_error&){return;}
    assert(false);
}
int main(){
    vector<uint> a(WORDS), ref(STRIDE), s(STRIDE);
    ifstream f("fixture",ios::binary);
    assert(f.read((char*)a.data(),4*WORDS));
    for(uint i=0;i<CASES;i++){
        assert(f.read((char*)ref.data(),4*STRIDE));
        for(auto fn:{safe_case,plain_case,fast_case}){
            fill(s.begin(),s.end(),UINT32_MAX);
            assert(fn(i,a.data(),s.data())==ref[((STEPS-1)%DEPTH)*WIDTH+WIDTH-1]);
            assert(ref==s);
        }
    }
    assert(maxLag==7);
    rejects([&]{past(s.data(),DEPTH,0,0);});
    rejects([&]{past(s.data(),1,1,0);});
    rejects([&]{past(s.data(),1,0,WIDTH);});
    rejects([]{idx(WORDS,WORDS);});
    rejects([]{checked_add(UINT32_MAX,1);});
    rejects([]{checked_mul(UINT32_MAX,2);});
    rejects([]{checked_sub(0,1);});
    rejects([]{shl(1,32);});
    rejects([]{shr(1,32);});
    rejects([]{divide(1,0);});
    rejects([]{rem(1,0);});
}
'''


def check(d):
    rng = random.Random(875)
    # Include both sides of the guards, immediate and late saturation,
    # multiple history wraps and a predecessor indexed by floor division.
    choices = (0, 1, 2, 31, 62, 63, 64, 65, 98)
    a = array('I', [rng.randrange(200) for _ in range(64)])
    assert a.itemsize == 4
    a.extend(rng.choice(choices) for _ in range(64*14*5))
    for depth in (15, 8):
        g = Grid(64, len(a), 15, 64, depth)
        cpu, metal = emit(other, g)
        assert 'row_segments' in cpu and 'threadgroup_barrier' in metal
        # Guard the portable vectorization shapes without requiring SIMD
        # support or depending on a particular compiler's diagnostics.
        assert '(dst+v_c)[u]=min(' in cpu
        assert 'const uint fillValue=min(' in cpu
        (d/'generated.hpp').write_text(cpu)
        (d/'test.cpp').write_text(harness)
        with (d/'fixture').open('wb') as f:
            a.tofile(f)
            for i in range(64):
                rows = []
                for t in range(15):
                    rows.append([other(i, a, t, c, lambda r, j: rows[r][j]) for c in range(64)])
                retained = [None]*depth
                for t, row in enumerate(rows):
                    retained[t % depth] = row
                for row in retained:
                    array('I', row).tofile(f)
        subprocess.run(['c++', '-std=c++20', '-O3', 'test.cpp', '-o', 'check'], cwd=d, check=True)
        subprocess.run(['./check'], cwd=d, check=True)
        print(f'Python and checked, plain, segmented C++ agree on {64*depth*64} cells at depth {depth}')
    scalar, _ = emit_source('def f(i,a,t,c,prior): return c ^ t', g)
    assert 'row_segments' not in scalar
    scalar, _ = emit_source('def f(i,a,t,c,prior):\n    x=[1]*2\n    return x[c%2]', g)
    assert 'row_segments' not in scalar
    for statement in ('a[i]=0', 'print(i)', 'while i: i=i-1', 'i=1', 'x=[0]*129'):
        try:
            emit_source(f'def f(i,a):\n    {statement}\n    return i', Grid(1, 1))
        except ValueError:
            continue
        raise AssertionError(statement)
    cli = [sys.executable, '-B', str(root.parent/'emit.py')]
    loops = root.parent/'loops'
    subprocess.run(cli+[loops/'search.py', d], check=True)
    for ext in ('hpp', 'metal'):
        name = 'scan.'+ext
        assert (d/name).read_bytes() == (loops/'example'/name).read_bytes()
    subprocess.run(cli+[root/'jobs.py', d, '--function', 'charge', '--cases', '26',
                        '--words', '45397', '--steps', '350', '--width', '1261', '--depth', '50'], check=True)
    import jobs
    h, m = emit(jobs.charge, Grid(26, 45397, 350, 1261, 50))
    assert h == (d/'generated.hpp').read_text() and m == (d/'generated.metal').read_text()
    print('Safety guards, fallback, frontend rejections and both emission paths passed')


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    with TemporaryDirectory() as td:
        check(Path(td))
