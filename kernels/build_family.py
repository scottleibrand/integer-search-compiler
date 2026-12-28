"""Compile the guard, CPU code and corresponding Metal source as one executable."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent


def build(family, dest, cpu=False):
    header, metal = family.emit()
    (dest/'generated.hpp').write_text(header)
    (dest/'generated.metal').write_text(metal)
    args = ['c++', '-std=c++20', '-O3', '-march=native']
    if sys.platform == 'darwin':
        args += ['-fblocks', '-fobjc-arc', '-framework', 'Foundation']
        args += ['-DCPU_ONLY'] if cpu else ['-framework', 'Metal']
    else:
        args += ['-x', 'c++']
    subprocess.run(args+['-I.', str(root/'adaptive.mm'), '-o', 'adaptive'], cwd=dest, check=True)
