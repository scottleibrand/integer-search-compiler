"""Run from the project root with python -m examples.sweep.bench."""
import ctypes
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time
import timeit
import numpy as np
import sklearn
from sklearn.metrics import confusion_matrix_at_thresholds
import isc
from isc.sweep import select_maximin, maximin_threshold
from .reference import select


def library(y, s):
    # sklearn emits descending thresholds. Our exact tie break needs ascending.
    rows = confusion_matrix_at_thresholds(y, s, pos_label=1)
    return select_maximin(tuple(x[::-1] for x in rows))


def stable(y, s):
    # Standalone NumPy control. No input checks.
    idx = s.argsort(kind='stable')
    a = s[idx]
    j = np.r_[0, np.flatnonzero(a[1:] != a[:-1]) + 1]
    c = np.r_[0, np.cumsum(y[idx], dtype=np.int64)]
    fn = c[j]
    tn = j - fn
    return select_maximin((tn, len(y)-c[-1]-tn, fn, c[-1]-fn, a[j]))


def native(root):
    out = Path(root)/'control.so'
    cxx = os.getenv('CXX', 'g++')
    print(subprocess.check_output([cxx,'--version'],text=True).splitlines()[0])
    start = time.perf_counter()
    subprocess.run([cxx,'-O3','-std=c++17','-shared','-fPIC',
                    str(Path(__file__).with_name('control.cpp')),'-o',str(out)],check=True)
    fn = ctypes.CDLL(str(out)).control
    fn.argtypes = [ctypes.c_int64,ctypes.c_void_p,ctypes.c_void_p,ctypes.c_int]
    fn.restype = ctypes.c_double
    print('control build seconds',round(time.perf_counter()-start,3))
    def call(y,s,grouped=False):
        assert (y.dtype == np.int64 and s.dtype == np.float64 and y.ndim == 1
                and y.shape == s.shape and y.flags.c_contiguous and s.flags.c_contiguous)
        return fn(len(y),y.ctypes.data,s.ctypes.data,grouped)
    return call


def main(root):
    print(platform.system(),platform.machine(),platform.python_version(),np.__version__,sklearn.__version__)
    call = native(root)
    site = isc.Site(select)
    methods = dict(loop=select,sklearn=library,stable=stable,sort=call,
                   hash=lambda y,s:call(y,s,True),sdk=maximin_threshold,site=site)
    rng = np.random.default_rng(381)
    print('n unique',*methods,'(median microseconds, warm)')
    for n, kinds in [(200,200),(1000,1000),(1000,16),(10000,10000),
                     (100000,100000),(100000,16),(1000000,1000000),(1000000,16)]:
        y = rng.integers(2,size=n,dtype=np.int64)
        s = (rng.random(n) if n == kinds else rng.integers(kinds,size=n).astype(float))
        expected = library(y,s).hex()
        measured = []
        for name, f in methods.items():
            if name == 'loop' and n > 1000:
                measured.append('-')
                continue
            assert f(y,s).hex() == expected, (name,n,kinds)
            timer = timeit.Timer(lambda: f(y,s))
            trials = max(1, min(1000, int(0.01 / max(timer.timeit(1),1e-9))))
            repeats = 3 if name == 'loop' else 9
            measured.append('%.2f' % (1e6 * statistics.median(timer.repeat(repeats,trials))/trials))
        print(n,len(np.unique(s)),*measured,flush=True)
    assert site.stats['fallback'] == 0


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        main(tmp)
