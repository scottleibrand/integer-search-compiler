"""Compile the guard, CPU code and corresponding Metal source as one executable."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent))
from native import compile_native


def build(family, dest, cpu=False, *, rows=False):
    header, metal = family.emit(rows=rows)
    (dest/'generated.hpp').write_text(header)
    (dest/'generated.metal').write_text(metal)
    compile_native(root/'adaptive.mm', 'adaptive', cwd=dest, cpu=cpu)
