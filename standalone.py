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
    parser.add_argument('--lean', type=Path, help='also check the Std-only family, coverage and rank proofs')
    backend=parser.add_mutually_exclusive_group()
    backend.add_argument('--metal', action='store_true', help='require the Metal scan on macOS')
    backend.add_argument('--cpu-only', action='store_true', help='build without Metal')
    args = parser.parse_args()
    env = {k:v for k,v in os.environ.items() if k not in ('PYTHONPATH', 'LEAN_PATH')}
    with TemporaryDirectory() as td:
        d = Path(td)/'compiler'
        env['ISC_CACHE_DIR']=str(Path(td)/'cache')
        shutil.copytree(root, d, ignore=shutil.ignore_patterns('.git', '.lake', '*.txt', '__pycache__'))
        for path in ('test.py', 'finite_test.py', 'sums_test.py', 'native_test.py', 'cache_test.py',
                     'sparse_test.py', 'period_demo.py', 'batch_cli_test.py', 'loops/batch_test.py',
                     'loops/test.py', 'kernels/test.py', 'kernels/family_test.py'):
            print('Checking', path, flush=True)
            cmd = [sys.executable, '-E', '-s', '-B', path]
            if args.metal and path in ('native_test.py','loops/test.py','kernels/family_test.py'):
                cmd.append('--metal')
            if args.cpu_only and path in ('native_test.py','loops/test.py','kernels/family_test.py'):
                cmd.append('--cpu-only')
            subprocess.run(cmd, cwd=d, check=True, env=env)
        # Exact-rank examples need no third-party libraries for the counts.
        subprocess.run([sys.executable, '-B', '-S', 'examples/exact_ranks/check.py'],
                       cwd=d, check=True, env=dict(env, PYTHONPATH=str(d)))
        route_cmd=[sys.executable,'-E','-s','-B','loops/bench.py','1','4','47','888','12',
                   '--modes','012345678','--audit','12345678']
        if args.cpu_only:
            route_cmd.append('--cpu-only')
        result=subprocess.run(route_cmd,cwd=d,check=True,env=env,text=True,stdout=subprocess.PIPE)
        print(result.stdout,end='',flush=True)
        if 'known witness recovered' not in result.stdout or 'mask audit 3 passed' not in result.stdout:
            raise RuntimeError('missing route control or CPU audit')
        if args.metal and 'mask audit 8 passed' not in result.stdout:
            raise RuntimeError('missing Metal route audit')
        if args.lean:
            for proof in ('kernels/Family.lean', 'finite/Coverage.lean', 'finite/RankTail.lean'):
                subprocess.run([args.lean.resolve(), '-DwarningAsError=true', proof], cwd=d, check=True, env=env)
        for path in ('emit.py', 'loops/batch.py', 'loops/bench.py', 'kernels/run.py', 'kernels/stream.py'):
            subprocess.run([sys.executable, '-E', '-s', '-B', path, '--help'],
                           cwd=d, check=True, env=env, stdout=subprocess.DEVNULL)
        print('Standalone checks passed')


if __name__ == '__main__':
    main()
