"""Private, process-shared cache of native layout libraries on macOS and Linux."""
from contextlib import contextmanager
import ctypes
from functools import lru_cache
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys
from tempfile import TemporaryDirectory

import native

CACHE_VERSION = 1
KEEP = 64


def _identity(path):
    p = Path(path).resolve()
    try:
        st = p.stat()
        return str(p), st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns
    except OSError:
        return str(p), None


@lru_cache
def _cpu():
    if sys.platform == 'darwin':
        from ctypes import c_size_t, byref, create_string_buffer
        buf = create_string_buffer(256)
        size = c_size_t(len(buf))
        if ctypes.CDLL(None).sysctlbyname(b'machdep.cpu.brand_string', buf, byref(size), None, 0)==0:
            return buf.value.decode()
    path = Path('/proc/cpuinfo')
    if path.is_file():
        keys = {'model name','flags','Features','CPU architecture','CPU part','isa'}
        return sorted({line for line in path.read_text().splitlines()
                       if line.partition(':')[0].strip() in keys})
    return os.uname().machine


def fingerprint(src, headers, cpu, flags, shader):
    """Bind the artifact to the generated layout, build inputs and local ABI."""
    compiler = os.environ.get('CXX','c++')
    executable = shutil.which(compiler)
    if not executable:
        raise FileNotFoundError(compiler)
    tools = [_identity(executable)]
    if sys.platform == 'darwin':
        # /usr/bin/c++ can be a shim for a separately updated toolchain.
        for path in ('/var/db/xcode_select_link','/Applications/Xcode.app/Contents/Developer',
                     '/Library/Developer/CommandLineTools',os.getenv('DEVELOPER_DIR')):
            if path:
                for child in ('','usr/bin/clang','Toolchains/XcodeDefault.xctoolchain/usr/bin/clang',
                              'Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk'):
                    tools.append(_identity(Path(path)/child))
    env = {k:os.getenv(k) for k in ('ISC_PORTABLE','SDKROOT','MACOSX_DEPLOYMENT_TARGET',
           'DEVELOPER_DIR','TOOLCHAINS','CPATH','CPLUS_INCLUDE_PATH','LIBRARY_PATH','COMPILER_PATH',
           'GCC_EXEC_PREFIX','CXX','ISC_CACHE_TAG')}
    host = os.uname()
    info = (CACHE_VERSION,host.sysname,host.release,host.machine,_cpu(),sys.byteorder,
            ctypes.sizeof(ctypes.c_void_p),tools,cpu,flags,env)
    digest = hashlib.sha256(json.dumps(info,sort_keys=True).encode())
    sources = [src,Path(native.__file__),native.root/'native.hpp',Path(__file__)]
    for path in sources:
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    digest.update(json.dumps([headers,shader],sort_keys=True).encode())
    return digest.hexdigest()


def _root(setting):
    if setting is False:
        return None
    if setting is True:
        base = os.getenv('ISC_CACHE_DIR')
        if base == 'off':
            return None
        if not base:
            base = (Path.home()/'Library/Caches' if sys.platform=='darwin' else
                    Path(os.getenv('XDG_CACHE_HOME') or Path.home()/'.cache'))
            base = base/'integer-search-compiler'
    else:
        base = setting
    root = Path(base).expanduser().absolute()
    root.mkdir(mode=0o700,parents=True,exist_ok=True)
    st = root.lstat()
    if not stat.S_ISDIR(st.st_mode) or st.st_uid!=os.getuid() or st.st_mode & 0o077:
        raise PermissionError('native cache must be a private, user-owned directory')
    return root


@contextmanager
def _exclusive(root):
    # One lock also serializes eviction with loads. No lock is held during solves.
    fd = os.open(root/'.build.lock', os.O_CREAT|os.O_RDWR|os.O_NOFOLLOW, 0o600)
    try:
        fcntl.flock(fd,fcntl.LOCK_EX)
        yield
    finally:
        os.close(fd)


def _regular(path):
    st = path.lstat()
    return stat.S_ISREG(st.st_mode) and st.st_uid==os.getuid() and not st.st_mode & 0o022


def _load(path, checksum):
    try:
        if (_regular(path) and _regular(checksum) and
                hashlib.sha256(path.read_bytes()).hexdigest()==checksum.read_text('ascii')):
            lib = ctypes.CDLL(str(path))
            os.utime(path,None)
            return lib
    except (OSError, UnicodeError):
        pass
    return None


def _trim(root, keep):
    items = []
    for path in root.glob('isc-*.so'):
        if path!=keep and re.fullmatch(r'isc-[0-9a-f]{64}\.so',path.name) and _regular(path):
            items.append((path.stat().st_mtime_ns,path))
    for _,path in sorted(items,reverse=True)[KEEP-1:]:
        path.unlink()
        path.with_suffix('.sha256').unlink(missing_ok=True)


def load(src, headers, cpu, shader, setting):
    flags = ['-dynamiclib'] if sys.platform=='darwin' else ['-shared','-fPIC']
    flags.append('-fvisibility=hidden')
    def build(directory):
        for name,content in headers.items():
            (directory/name).write_text(content)
        binary = directory/'objective.so'
        used_metal = native.compile_native(src,binary,cwd=directory,cpu=cpu,extra=flags)
        return binary,used_metal

    try:
        root = _root(setting)
    except OSError:
        if setting is not True or os.getenv('ISC_CACHE_DIR'):
            raise
        root = None
        setting = None
    if root is None:
        with TemporaryDirectory() as td:
            binary,_ = build(Path(td).resolve())
            return ctypes.CDLL(str(binary)),dict(status='disabled' if setting is False or setting is True
                                                 else 'unavailable')
    key = fingerprint(src,headers,cpu,flags,shader)
    path = root/('isc-'+key+'.so')
    checksum = path.with_suffix('.sha256')
    with _exclusive(root):
        lib = _load(path,checksum)
        if lib is not None:
            return lib,dict(status='hit',key=key)
        # Publish only after successful linking and loading. A crash between
        # the two replacements leaves a miss. Never modify a mapped file.
        with TemporaryDirectory(dir=root) as td:
            binary,used_metal = build(Path(td).resolve())
            lib = ctypes.CDLL(str(binary))
            if not cpu and not used_metal:
                return lib,dict(status='toolchain-fallback',key=key)
            signature = binary.with_suffix('.sha256')
            signature.write_text(hashlib.sha256(binary.read_bytes()).hexdigest(),'ascii')
            os.replace(binary,path)
            os.replace(signature,checksum)
        _trim(root,path)
        return lib,dict(status='built',key=key)
