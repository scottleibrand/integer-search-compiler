"""Run from the Silesia work directory. Only the CSV leaves it."""
import csv
import math
from pathlib import Path
import subprocess
import sys
import zlib

MEMBERS = "dickens mozilla mr nci ooffice osdb reymont samba sao webster x-ray xml".split()
FIELDS = "name step width bytes tokens level10 fixed arbitrated grid kept bits blocks zopfli".split()


def verify(path, original):
    encoded = path.read_bytes()
    dec = zlib.decompressobj(-15)
    if dec.decompress(encoded) != original or not dec.eof or dec.unused_data:
        raise ValueError(path)
    return len(encoded)


def report(raw, output, control, members, shape):
    rows = []
    for line in csv.reader(raw):
        name = Path(line[0]).name
        step, width, size, tokens, base, fixed, heuristic, grid, kept, bits, blocks, _, _ = map(int, line[1:])
        src = (Path('data') / name).read_bytes()
        if ((step, width) != shape or len(src) != size or verify(output/name, src) != kept or
                kept != min(base, grid) or (bits+7)//8 != grid):
            raise ValueError(line)
        if 8192 % step == 0 and width*step >= 8192 and grid > fixed:
            raise ValueError("fixed partition was feasible")
        rows.append([name, step, width, size, tokens, base, fixed, heuristic, grid,
                     kept, bits, blocks, verify(control/name, src)])
    if sorted(row[0] for row in rows) != sorted(members):
        raise ValueError("missing or duplicate samples")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(FIELDS)
    writer.writerows(sorted(rows))
    for col in [5, 6, 7, 8, 9, 12]:
        ratio = math.exp(sum(math.log(r[col]/r[3]) for r in rows)/len(rows))
        print(FIELDS[col], sum(r[col] for r in rows), ratio, file=sys.stderr)


if __name__ == "__main__":
    control = Path("control")
    small = sys.argv[1:2] == ["fine"]
    output = Path("fine" if small else "out")
    members = ["xml", "reymont", "ooffice"] if small else MEMBERS
    shape = (1024, 32) if small else (4096, 8)
    raw_path = Path("fine.csv" if small else "raw.csv")
    if len(sys.argv) > 1 + int(small):
        raw_path = Path(sys.argv[-1])
    else:
        import zopfli.zlib
        control.mkdir(exist_ok=True)
        output.mkdir(exist_ok=True)
        with raw_path.open("w") as raw:
            for name in members:
                src = Path("data") / name
                # Strip the two-byte zlib header and four-byte Adler trailer.
                (control/name).write_bytes(zopfli.zlib.compress(src.read_bytes(), numiterations=15)[2:-4])
                subprocess.run(["zip/.lake/build/bin/blocks", src, output/name, *map(str, shape)],
                               check=True, stdout=raw)
    with raw_path.open() as raw:
        report(raw, output, control, members, shape)
