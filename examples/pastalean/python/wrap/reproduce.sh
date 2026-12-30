#!/usr/bin/env bash
# Pass a locally built CPython checkout and the candidate's Lib/textwrap.py.
set -euo pipefail
cd "$(dirname "$0")"
cpy=$(realpath "${1:?built CPython checkout}")
pr=$(realpath "${2:?PR textwrap.py}")
printf '%s  %s\n' 497e5c612bdc9b60ef344fe49fef1df9855e30d80547e7dc6aec153988c83d4a "$cpy/Lib/textwrap.py" \
  1d50703381d6509c5cf1cce7ebc706641b842716a6bee5ab74acb618eca4ef95 "$pr" | sha256sum -c -
b64=$(mktemp)
trap 'rm -f "$b64"' EXIT
python3 -c 'import base64,random,sys;sys.stdout.buffer.write(base64.b64encode(random.Random(72).randbytes(1048576)))' > "$b64"
export PYTHONPATH="$cpy/Modules:$cpy/Lib"
"$cpy/python" -BS suite.py
"$cpy/python" -BS bench.py "$pr" "$b64"
