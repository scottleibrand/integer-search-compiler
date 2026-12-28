"""Compare accelerator or emulator and compiled CPU to unbounded Python."""
import argparse
from pathlib import Path
from random import Random
from struct import pack
from subprocess import run
from tempfile import TemporaryDirectory
from batch import build
from test import cases, parse


def test(backend):
    rng = Random(777)
    with TemporaryDirectory() as temp:
        d = Path(temp)
        for name, src, primes, a, b, exponent, shifts, need in cases():
            plan = parse(src).plan(primes)
            plan.write(d)
            xs = [0, 1, 2**32-1, 2**63, 2**64-1, 2196376850869726373//2]
            xs.extend(rng.getrandbits(64) for _ in range(1025))
            data, expected = bytearray(), bytearray()
            for i,x in enumerate(xs):
                valid = 0xffffffff if i < 7 else rng.getrandbits(32)
                bits = sum(1<<j for j,t in enumerate(shifts)
                           if any((a*x+b-t)%(p**exponent)==0 for p in primes))
                data += pack('<QI', x, valid)
                expected += pack('<I', bits | (((bits & valid).bit_count() >= need) << 31))
            # Exercise a full batch and a tail without repeating oracle work.
            repeats = 64 if name=='routeA' else 1
            for mode in ('cpu',backend):
                exe=d/mode
                build(d, mode, exe)
                proc=run([exe],cwd=d,input=data*repeats,capture_output=True)
                if proc.returncode or proc.stdout != expected*repeats:
                    raise AssertionError((name, mode, proc.returncode, proc.stderr[:500]))
                if name=='routeA':
                    truncated=run([exe],cwd=d,input=data[:-1],capture_output=True)
                    if truncated.returncode != 1 or b'invalid input batch' not in truncated.stderr:
                        raise AssertionError((mode, 'accepted truncated record'))
            print(name, len(xs)*repeats, 'CPU and',backend,'match Python', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend',choices=('emulate','opencl','cuda','hip'),default='emulate')
    test(parser.parse_args().backend)
