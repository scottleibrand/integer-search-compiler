"""Portable CPU acceptance tests for family analysis, CLI and the stream runtime."""
import ast
import argparse
import os
import itertools
import json
import random
import subprocess
import sys
from array import array
from inspect import getsource
from pathlib import Path
from tempfile import TemporaryDirectory

from bounds import MAX, Unproved, arithmetic, certify, truth
from compiler import Grid

root = Path(__file__).resolve().parent


def choose(i, a, t, c, prior):
    if t == 0:
        return 0
    wait = prior(t-1, c)
    if c < 1:
        return wait
    return max(wait, prior(t-1, c-1) + a[i*10+t-1])


def check_runtime(d, args):
    schema = [(0, MAX//5)]*1000
    # The analyzer has a single output range per time step, hence it
    # conservatively assumes one reward at each of the ten steps.
    try:
        certify(getsource(choose), Grid(100, 1000, 11, 6), schema)
    except Unproved:
        pass
    else:
        raise AssertionError('expected conservative refusal')
    schema = [(0, MAX//10)]*1000
    family = certify(getsource(choose), Grid(100, 1000, 11, 6), schema)
    assert family.grid.depth == 2
    assert all(r == ((10*i, 10*i+10),) for i, r in enumerate(family.reads))
    (d/'schema.json').write_text(json.dumps(schema))
    (d/'choose.py').write_text(getsource(choose))
    cmd = [sys.executable, '-B', str(root.parent/'emit.py'), 'choose.py', 'bin',
           '--cases', '100', '--words', '1000', '--steps', '11', '--width', '6',
           '--bounds', 'schema.json', '--rows']
    if args.cpu_only:
        cmd.append('--cpu-only')
    subprocess.run(cmd, cwd=d, check=True)
    rng = random.Random(109)
    data = array('I', [0]*1000)
    frames, expected = [], []
    for j in range(50):
        if j == 1:
            data = array('I', [MAX//10]*1000)
        elif j == 2 or j == 27:
            data = array('I', (rng.randrange(MAX//10+1) for _ in data))
        elif j > 2 and j != 30:
            data[rng.randrange(1000)] = rng.randrange(MAX//10+1)
        frames.append(data.tobytes())
        expected.append(array('I', (sum(sorted(data[i:i+10])[-5:])
                                     for i in range(0, 1000, 10))).tobytes())
    exe = str(d/'bin'/'adaptive')
    def invoke(mode, n, stream, ok=True, **settings):
        p = subprocess.run([exe, mode, str(n)], input=stream, cwd=d,
                           capture_output=True, env={**os.environ, **settings})
        assert (p.returncode == 0) == ok, p.stderr
        return p
    for n in (0, 12):
        result = invoke('run', n, b''.join(frames))
        if n == 0:
            assert b'selected reuse' in result.stderr
        assert result.stdout == b''.join(expected[n:])
    (d/'expected.bin').write_bytes(expected[0])
    audit = invoke('audit', 12, b''.join(frames))
    assert b'dirty=0\n' in audit.stderr and b'dirty=1\n' in audit.stderr and b'dirty=100\n' in audit.stderr
    has_metal = b'train metal ' in audit.stderr
    if args.metal:
        assert has_metal, audit.stderr
    if args.cpu_only or sys.platform != 'darwin':
        assert not has_metal
    # Exercise the *same* executable with device visibility disabled. The
    # audit compares every CPU candidate independently against checked results.
    disabled = invoke('audit', 12, b''.join(frames), ISC_DISABLE_METAL='1', ISC_WORKERS='4')
    assert b'workers 4 eligible cpu split reuse\n' in disabled.stderr, disabled.stderr
    for mode in ('run', 'full', 'rows'):
        single = invoke(mode, 0, b''.join(frames), ISC_WORKERS='1', ISC_DISABLE_METAL='1')
        multi = invoke(mode, 0, b''.join(frames), ISC_WORKERS='4', ISC_DISABLE_METAL='1')
        assert single.stdout == multi.stdout == b''.join(expected)
    print('Automatic backend:', 'CPU + Metal' if has_metal else 'CPU')
    print('Hidden-device audit retained plain, split and reuse paths. One and four workers agree.')
    for bad in (frames[0][:-1], array('I', [MAX]+[0]*999).tobytes()):
        assert not invoke('rows', 0, bad, False).stdout
        for n in (0, 12):
            result = invoke('run', n, b''.join(frames[:n])+bad, False)
            assert not result.stdout
    print('Cold and calibrated outputs match sorting, all cache cases and malformed frames checked')


def rejects():
    bad_maps = [
        'return a[i]', 'return 1 // a[0]', 'return 1 % a[0]', 'return a[0]-1',
        'return a[0]+4294967295', 'return a[0]*4294967295', 'return i >> a[0]',
        'return 2 << a[0]', 'x=[0]*2\n    return x[i]', 'x=[0]*2\n    x[i]=1\n    return 2',
        'for j in range(a[0]): x=j\n    return 0',
        'x=a[0]\n    y=a[1]\n    if x<y: return 0\n    x=0\n    return x-y',
        'x=a[0]\n    y=a[1]\n    if x<y: return 0\n    y=32\n    return x-y',
        'x=0\n    if i: x=4\n    return a[x]',
        'x=[0]*2\n    x[i%2]=3\n    return a[x[0]]',
    ]
    bad_rows = ['return prior(t, c)', 'return prior(t-1, c)',
                'if t==0: return 0\n    return prior(t-1, c+1)',
                'if t==0: return 4294967295\n    return prior(t-1,c)+1']
    for block in bad_maps + bad_rows:
        staged = block in bad_rows
        params = 'i,a,t,c,prior' if staged else 'i,a'
        try:
            certify(f'def f({params}):\n    '+block, Grid(3, 2, 3, 4) if staged else Grid(3, 2),
                    [(0,32)]*2)
        except Unproved:
            continue
        raise AssertionError(block)
    print(len(bad_maps)+len(bad_rows), 'unproved programs rejected')


def intervals():
    import operator as op
    ops = {ast.Add:op.add, ast.Sub:op.sub, ast.Mult:op.mul, ast.Mod:op.mod,
           ast.FloorDiv:op.floordiv, ast.BitAnd:op.and_, ast.BitOr:op.or_, ast.BitXor:op.xor,
           ast.LShift:op.lshift, ast.RShift:op.rshift}
    comps = {ast.Eq:op.eq, ast.NotEq:op.ne, ast.Lt:op.lt, ast.LtE:op.le, ast.Gt:op.gt, ast.GtE:op.ge}
    limits = list(itertools.combinations_with_replacement(range(8), 2))
    checks = 0
    for x, y in itertools.product(limits, repeat=2):
        for kind, fn in (ops | comps).items():
            try:
                lo, hi = (arithmetic if kind in ops else truth)(kind, x, y)
            except Unproved:
                continue
            for a in range(x[0], x[1]+1):
                for b in range(y[0], y[1]+1):
                    assert lo <= fn(a,b) <= hi
                    checks += 1
    print(checks, 'small interval checks passed')


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    intervals()
    rejects()
    parser=argparse.ArgumentParser()
    backend=parser.add_mutually_exclusive_group()
    backend.add_argument('--cpu-only', action='store_true')
    backend.add_argument('--metal', action='store_true')
    args=parser.parse_args()
    with TemporaryDirectory() as td:
        check_runtime(Path(td), args)
