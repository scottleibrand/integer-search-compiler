"""Run under the pinned CPython with -S, passing the PR file as argv[1]."""
import sys
import textwrap
import time
import itertools
from kernel import copying, indexed
from adapter import eligible, wrap

pr = {"__name__": "candidate"}
with open(sys.argv[1], "rb") as f:
    exec(compile(f.read(), sys.argv[1], 'exec'), pr)
proposal = pr["wrap"]


def outcome(f, x, w, opts):
    try:
        return f(x, w, **opts)
    except Exception as e:
        return type(e), str(e)


def validate():
    n = 0
    for k in range(6):
        for chars in itertools.product("aX+/", repeat=k):
            x = "".join(chars)
            for w in range(1, 8):
                assert copying(x, w) == indexed(x, w) == textwrap.wrap(x, w)
                n += 1
    for x in ["a"*k for k in (4095,4096,4097,8192)] + [
            "a"*4096 + c + "y"*20 for c in ("-", " ", "\n", "\t", "\x1c", "ü", "+", "/", "=", "\x00")]:
        for w in (0, -1, 1, 2, 70, 76, 4096, 10000):
            for opts in ({}, {"max_lines": 2}, {"break_long_words": False}, {"initial_indent": ">"}):
                assert outcome(wrap,x,w,opts) == outcome(textwrap.wrap,x,w,opts)
                n += 1
    print(n, "checks passed")


def measure(name,x,w):
    fs = (textwrap.wrap, proposal, wrap)
    if eligible(x,w):
        fs += (indexed,)
    out = [f(x,w) for f in fs]
    assert all(y == out[0] for y in out)
    times = [[] for _ in fs]
    for r in range(5):
        for j in range(len(fs)):
            i = (r+j)%len(fs)
            start = time.perf_counter_ns()
            fs[i](x,w)
            times[i].append((time.perf_counter_ns()-start)/1e6)
    a,b,c,*direct = [sorted(t)[2] for t in times]
    print(name,len(x),w,eligible(x,w), *(round(v,3) for v in [a,b,c,a/c,b/c,*direct]),flush=True)


print(sys.version)
validate()
print("case chars width fast main_ms PR_ms adapter_ms main_ratio PR_ratio direct_ms_if_eligible")
for size in (400000,800000,1600000,3200000):
    measure("word","x"*size,70)
with open(sys.argv[2],"rb") as f:
    measure("base64",f.read().decode("ascii"),76)
measure("paragraph","the quick brown fox "*10000,70)
measure("hyphens","a-b"*30000,70)
