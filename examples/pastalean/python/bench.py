"""Exercise the same Python functions that the proof replay translates."""
from itertools import product
from pathlib import Path
from statistics import median
from timeit import Timer
import platform
import sys

here = Path(__file__).resolve().parent
ns = {}
for path in (here.parents[1] / "veripy/delayed.py", here / "optimized.py", here / "dispatch.py", here / "Euler.py"):
    exec(compile(path.read_text(), str(path), "exec"), ns)

def compare(left, right, args):
    if ns[left](*args) != ns[right](*args):
        raise ValueError((left, right, args))

def measure(name, args):
    f = ns[name]
    timer = Timer(lambda: f(*args))
    runs = max(1, min(200000, int(.05 / max(timer.timeit(3)/3, 1e-9))))
    return median(timer.repeat(5, runs)) * 1e6 / runs

def report(label, left, right, *args):
    compare(left, right, args)
    a, b = measure(left, args), measure(right, args)
    if left == "delayed":
        compare(left, "dispatch", args)
        d = measure("dispatch", args)
        print(f"{label:20s} {a:11.3f} {b:11.3f} {d:11.3f} {a/d:10.2f}x")
        return
    print(f"{label:20s} {a:11.3f} {b:11.3f} {a/b:10.2f}x")

if __name__ == "__main__":
    print(sys.version.split()[0], platform.machine())
    lists = [list(p) for k in range(4) for p in product((-1,0,1), repeat=k)]
    test = list(product(lists, lists + [list(range(8)), [0]*9], range(4,11)))
    for args in test:
        compare("delayed", "optimized", args)
        compare("delayed", "dispatch", args)
    for n in range(-100,1001):
        compare("loop", "repaired", (n,))
    print(len(test), "pair checks and 1101 Euler checks passed")
    print("Euler at -2 (loop, formula, repaired)", [ns[f](-2) for f in ("loop","formula","repaired")])
    print("Median microseconds per call (original, uniform check, dispatch, original/dispatch)")
    for n in (100,1000,3000):
        ys = list(range(n))
        report(f"constant {n}", "delayed", "optimized", [1]*n, ys, n//2)
        report(f"mixed {n}", "delayed", "optimized", ys.copy(), ys, n//2)
    report("single column","delayed","optimized",list(range(100000)),[3],50000)
    print("Euler: loop, repaired, loop/repaired")
    for n in (100,10000,1000000):
        report(f"Euler {n}", "loop", "repaired", n)
