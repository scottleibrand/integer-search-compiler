"""One fresh compiler cache, then three fresh processes reusing it."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess as sp
import sys
from time import perf_counter_ns as now


def probe():
    from scipy.stats import _wilcoxon as core
    import numpy as np
    import isc
    old=core._get_wilcoxon_distr
    t=now()
    site=isc.Site(old)
    t1=now()
    out=site(500)
    end=now()
    assert np.array_equal(out,old(500))
    print(json.dumps(dict(cache=site.info['status'],bind_and_build_ns=t1-t,first_ns=end-t1)))


if __name__=='__main__':
    if len(sys.argv)>1:
        probe()
    else:
        with TemporaryDirectory() as d:
            measurements=[json.loads(sp.check_output(
                [sys.executable,'-m','examples.sites.startup','probe'],
                env=dict(os.environ, ISC_CACHE_DIR=str(Path(d)/'cache')))) for i in range(4)]
            print(json.dumps(measurements,indent=2))
