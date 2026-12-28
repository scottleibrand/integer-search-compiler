"""Build a private host library once per Python process. No code generation on iOS."""
import ctypes as c
from functools import lru_cache
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

I, L, U = c.c_int32, c.c_int64, c.c_uint64


class Row(c.Structure):
    _fields_ = [('score', L), ('group', I), ('preferred', I), ('protected', I)]


class Edge(c.Structure):
    _fields_ = [('a', I), ('b', I), ('cost', L)]


class Value(c.Structure):
    _fields_ = [('protected', I), ('repeats', I), ('shortfall', I), ('utility', L)]

    def key(self):
        return self.protected, -self.repeats, -self.shortfall, self.utility


class Result(c.Structure):
    _fields_ = [('value', Value), ('bound', Value), ('nodes', U), ('found', I), ('complete', I)]


Stop = c.CFUNCTYPE(I, c.c_void_p)


@lru_cache(None)
def library():
    root = Path(__file__).resolve().parent / 'native'
    with TemporaryDirectory(prefix='isc-select-') as tmp:
        path = Path(tmp) / 'selection.so'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-shared', '-fPIC', '-O3',
                        '-I', root / 'include', root / 'selection.cpp', '-o', path], check=True)
        f = c.CDLL(str(path)).isc_select_v1
    ptr = c.POINTER(I)
    f.argtypes = [c.POINTER(Row), I, ptr, ptr, I, I, c.POINTER(Edge), I, ptr, I,
                  ptr, ptr, U, Stop, c.c_void_p, ptr, c.POINTER(Result)]
    f.restype = I
    return f


def solve(rows, weights, targets, flags, pairs, pinned, warm, exclude, nodes, cancel):
    def indices(values):
        return (I * len(values))(*values) if values else None

    errors = []

    def check(_):
        try:
            return int(bool(cancel()))
        except BaseException as e:
            errors.append(e)
            return 1

    n, k = len(rows), len(weights)
    if len(targets) != k or len(warm) not in (0,k) or len(exclude) not in (0,k):
        raise ValueError('unaligned selection arrays')
    result = Result()
    output = (I*k)()
    code = library()((Row*n)(*rows), n, indices(weights), indices(targets), k, flags,
                     (Edge*len(pairs))(*pairs), len(pairs), indices(pinned), len(pinned),
                     indices(warm), indices(exclude), nodes, Stop(check) if cancel else Stop(),
                     None, output, c.byref(result))
    if errors:
        raise errors[0]
    if code == -2:
        raise OverflowError('objective may exceed signed int64, reduce the fixed-point scale')
    if code:
        raise ValueError('invalid selection model')
    return result, tuple(output)
