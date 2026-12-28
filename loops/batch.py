"""Build and run a previously emitted divisibility scan on batches of <QI> records."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import subprocess
import sys

source = Path(__file__).with_suffix('.cpp')
backends = ('cuda','hip','opencl','cpu')


def build(directory, backend, output):
    args = ['-O3','-std=c++20','-I'+str(directory.resolve())]
    cxx = os.getenv('CXX','c++')
    libs = []
    if backend == 'cuda':
        cxx = 'nvcc'
        args += ['-x','cu','-DISC_CUDA']
    elif backend == 'hip':
        cxx = 'hipcc'
        args += ['-x','hip','-DISC_HIP']
    elif backend == 'opencl':
        args += ['-DISC_OPENCL_HOST']
        libs = ['-framework','OpenCL'] if sys.platform == 'darwin' else ['-lOpenCL']
    elif backend == 'cpu':
        args += ['-march=native']
    elif backend == 'emulate':
        args += ['-DISC_EMULATE']
    else:
        raise ValueError(backend)
    subprocess.run([cxx,*args,str(source),*libs,'-o',str(output)],check=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory', type=Path)
    ap.add_argument('--backend', choices=('auto',*backends,'emulate'),default='auto')
    args=ap.parse_args()
    directory=args.directory.resolve()
    with TemporaryDirectory() as td:
        for name in backends if args.backend=='auto' else (args.backend,):
            binary=Path(td)/name
            try:
                build(directory,name,binary)
            except (FileNotFoundError,subprocess.CalledProcessError):
                if args.backend!='auto' or name=='cpu':
                    raise
                continue
            # Code 77 is only returned before the first read from standard input.
            proc=subprocess.run([binary],cwd=directory)
            if proc.returncode==77 and args.backend=='auto':
                continue
            if proc.returncode==77:
                ap.error(f'no usable {name} GPU')
            proc.check_returncode()
            print('scan backend',name,file=sys.stderr)
            return
    ap.error('no usable compiler or device')


if __name__=='__main__':
    main()
