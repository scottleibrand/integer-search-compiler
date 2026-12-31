"""From the replay's lazy/ directory, run the fixed comparison once."""
import hashlib
import os
from pathlib import Path
import random
import sys

# These are the original confirmation binaries and local receiver.
sys.path.insert(0, str(Path.cwd()))
from compare import trial

# stripes, compression, input MiB, Mbit/s, delay ms, number of pairs
CASES = [(16, 1, 1600, 1000, 10, 24), (16, 1, 4096, 1000, 10, 12),
         (4, 0, 1024, 5000, 50, 24), (1, 0, 512, 1000, 30, 10),
         (4, 0, 256, 5000, 50, 24)]


def schedule():
    jobs = [(n, z, mib, rate, delay, i % 2)
            for n, z, mib, rate, delay, count in CASES for i in range(count)]
    random.Random(20070517).shuffle(jobs)
    for k, (n, z, mib, rate, delay, reverse) in enumerate(jobs, 1):
        for v in (("final", "unchanged") if reverse else ("unchanged", "final")):
            yield k, v, n, z, mib, rate, delay


if __name__ == "__main__":
    with open("rows.bin", "rb") as src:
        if hashlib.file_digest(src, "sha256").hexdigest() != "4a32b3f02f716d52e265b84dd6b60886dd7a8bc6651ac966ed97144486f956e0":
            raise ValueError("unexpected dataset")
    with open("fresh.csv", "x") as out:
        print("pair,variant,mbps,ms,stripes,concurrency,compressed,input_mib,encoded,peak_per_file,parts,peak_rss,micros", file=out, flush=True)
        for k, v, n, z, mib, rate, delay in schedule():
            os.environ["VARIANT"] = "client-" + v
            print(k, v, rate, delay, trial(n, 0, z, mib, rate, delay), sep=",", file=out, flush=True)
