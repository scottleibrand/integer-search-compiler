"""Exercise the public command line from a scratch directory."""
import argparse
import json
from pathlib import Path
import struct
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

base = Path(__file__).resolve().parent
source = base/'loops'/'search.py'


def test(accelerator):
    with TemporaryDirectory() as td:
        out = Path(td)
        emit = [executable, '-B', base/'emit.py', source, out, '--lower', '5', '--upper', '7']
        run([*emit, '--period', '--valid', '0xff'], cwd=td, check=True)
        histogram = json.loads((out/'period.json').read_text())
        expected = [0]*9
        data, bits = bytearray(), bytearray()
        for x in range(25*49):
            mask = sum(1 << j for j in range(16) if any((2*x+1-2**(j+1))%q==0 for q in (25,49)))
            data += struct.pack('<QI', x, 255)
            expected[(mask & 255).bit_count()] += 1
            bits += struct.pack('<I', mask | (((mask & 255).bit_count() >= 6)<<31))
        if expected != list(map(int, histogram['counts'])) or histogram['passing'] != str(sum(expected[6:])):
            raise AssertionError(histogram)
        run(emit, cwd=td, check=True)
        for mode in (['cpu','auto'] if accelerator else ['cpu']):
            args = [executable, '-B', base/'loops'/'batch.py', out, '--backend', mode]
            p = run(args, cwd=td, check=True, input=data, stdout=-1)
            if p.stdout != bits:
                raise AssertionError(mode)
        print('period.json and packed scan results agree with exhaustive search')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--auto', action='store_true', help='also test device selection')
    test(parser.parse_args().auto)
