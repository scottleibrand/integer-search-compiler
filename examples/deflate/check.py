"""Fail closed on omitted or extra axioms, including admitted proofs."""
import re
import subprocess
import sys

EXPECTED = {
    "Segment": {"Segment.optimal", "Segment.total_eq", "Bridge.keep_size", "Bridge.keep_sound"},
    "Audit": {"Zip.Native.Deflate.Grid." + name for name in
              ["prices_eq", "grid_optimal", "roundtrip", "no_regression"]},
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(module):
    text = subprocess.check_output(["lake", "env", "lean", module + ".lean"],
                                   text=True)
    print(text, end="")
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    if {k for k, _ in entries} != EXPECTED[module] or "sorry" in text:
        raise SystemExit(f"Missing or unexpected proof report in {module}")
    for name, axioms in entries:
        extra = set(re.split(r",\s*", axioms.strip())) - ALLOWED
        if extra:
            raise SystemExit(f"{name} depends on {extra}")


if __name__ == "__main__":
    for module in sys.argv[1:] or EXPECTED:
        check(module)
