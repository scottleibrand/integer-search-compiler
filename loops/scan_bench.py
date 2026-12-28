"""Time the emitted filter alone against the old loop and the bundled hand scan."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from lowering import parse,prime
from native import compile_native

root=Path(__file__).resolve().parent
if __name__=='__main__':
    with TemporaryDirectory() as d:
        plan=parse((root/'search.py').read_text()).plan([i for i in range(5,1601) if prime(i)])
        plan.write(d)
        compile_native(root/'scan_bench.cpp','compare',cwd=d,cpu=True)
        run(['./compare'],cwd=d,check=True)
