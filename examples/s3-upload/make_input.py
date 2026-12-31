"""Pack fixed-width taxi rows for compression tests. No raw data in Git."""
import hashlib
from pathlib import Path
import numpy as np
import pyarrow.parquet as pq
p=Path('01.parquet')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='c4d59da7bbc8abaeeeb1727947ee93d9891a71acb42854bd80db1571b2030510'
with open('rows.bin','wb') as out:
    for batch in pq.ParquetFile(p).iter_batches():
        cols=[a.to_numpy(zero_copy_only=False) for a in batch.columns if 'string' not in str(a.type)]
        np.rec.fromarrays(cols).tofile(out)
print(Path('rows.bin').stat().st_size)
