"""Common C++20 build flags. Device discovery happens in the executable."""
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent


def compile_native(src, output, *, cwd, extra=(), cpu=False):
    # ISC_PORTABLE exercises exactly the non-Darwin build on a Mac as well.
    apple = sys.platform == 'darwin' and os.getenv('ISC_PORTABLE') != '1'
    flags = [os.getenv('CXX', 'c++'), '-std=c++20', '-O3', '-march=native',
             '-pthread', '-I'+str(root), '-I'+str(Path(cwd).resolve()), *extra]
    if apple and not cpu:
        # Only fall back on missing build support. Do not hide errors in our source.
        metal = ['-x', 'objective-c++', '-fobjc-arc', '-fblocks',
                 '-framework', 'Foundation', '-framework', 'Metal']
        probe = '#import <Foundation/Foundation.h>\n#import <Metal/Metal.h>\nint main(){return 0;}\n'
        check = subprocess.run(flags[:5]+metal+['-','-o',os.devnull], input=probe,
                               capture_output=True, text=True, cwd=cwd)
        if not check.returncode:
            flags += metal + ['-DISC_METAL']
        else:
            print('Metal toolchain unavailable, building CPU only', file=sys.stderr)
    if '-DISC_METAL' not in flags:
        flags += ['-x', 'c++']
    if apple:
        flags += ['-DISC_DISPATCH']
    subprocess.run([*flags, str(src), '-o', str(output)], cwd=cwd, check=True)
    return '-DISC_METAL' in flags
