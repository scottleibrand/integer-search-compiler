"""Generate kernel-checked proofs for the shared core and all eight queries."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys

from isc import technique
from isc.multisets import counts, flint_row
from isc.multiset_proof import Certificate


def fixture():
    requests = [([1,2,3]*24+[j,j+2],72+j%5) for j in range(1,9)]
    records = []
    def record(caps):
        row = flint_row(caps)
        records.append((caps,row))
        return row
    info = {}
    answers = counts(requests, propose=record, report=info)
    assert info['checked-plugin'] == len(records) == 1
    caps, row = records[0]
    return Certificate(caps,row,[(c,k,v) for (c,k),v in zip(requests,answers,strict=True)])


def digits():
    from collections import Counter
    from sklearn.datasets import load_digits
    from .bench import workload
    q, _ = workload(Counter(map(int,load_digits().target)),1,800)
    qs = [(tuple(bag.values()),k) for bag,k in q]
    records = []
    def record(caps):
        row = flint_row(caps)
        records.append((caps,row))
        return row
    info = {}
    values = counts(qs,propose=record,report=info)
    assert info['checked-plugin'] == len(records) == 1
    results = json.loads(Path(__file__).with_name('results.json').read_text())
    digest = sha256(json.dumps(values).encode()).hexdigest()
    if digest != results['digits']['answer_sha256']:
        raise AssertionError('ordered answers do not match benchmark')
    caps,row = records[0]
    # The proof checks each original order, including repeated shapes.
    return Certificate(caps,row,[(c,k,v) for (c,k),v in zip(qs,values,strict=True)])


if __name__ == '__main__':
    plan = digits() if '--digits' in sys.argv else fixture()
    technique('verify')(plan,lean=shutil.which('lean'))
    print('\nVerified',len(plan.claims),'claims')
