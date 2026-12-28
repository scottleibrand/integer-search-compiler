"""Run core suites from a temporary copy without the research data or git history."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, help='also check the Std-only family proof')
    parser.add_argument('--metal', action='store_true', help='also test the Metal scan on macOS')
    args = parser.parse_args()
    env = {k:v for k,v in os.environ.items() if k not in ('PYTHONPATH', 'LEAN_PATH')}
    with TemporaryDirectory() as td:
        d = Path(td)/'compiler'
        shutil.copytree(root, d, ignore=shutil.ignore_patterns('.git', '.lake', '*.txt', '__pycache__'))
        for path in ('test.py', 'loops/test.py', 'kernels/test.py', 'kernels/family_test.py'):
            print('Checking', path, flush=True)
            cmd = [sys.executable, '-E', '-s', '-B', path]
            if args.metal and path == 'loops/test.py':
                cmd.append('--metal')
            subprocess.run(cmd, cwd=d, check=True, env=env)
        if args.lean:
            subprocess.run([args.lean.resolve(), 'kernels/Family.lean'], cwd=d, check=True, env=env)
        for path in ('emit.py', 'loops/bench.py', 'kernels/run.py', 'kernels/stream.py'):
            subprocess.run([sys.executable, '-E', '-s', '-B', path, '--help'],
                           cwd=d, check=True, env=env, stdout=subprocess.DEVNULL)
        print('Standalone checks passed')


if __name__ == '__main__':
    main()
