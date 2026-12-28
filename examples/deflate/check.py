"""Fail closed on omitted or extra axioms, including admitted proofs."""
import re
import subprocess
import sys

EXPECTED = {
    "Segment": {"Segment.optimal", "Segment.total_eq", "Bridge.keep_size", "Bridge.keep_sound"},
    "Upstream": {"Zip.Native.Deflate." + name for name in
                 ["inflate_deflateRaw", "unpackTok_packTok", "tokenFreqsP_append",
                  "emitSharedBlocksAt_decode", "lz77OptimalIter_encodable", "lz77OptimalIter_resolves"]},
    "Audit": {"Zip.Native.Deflate.Grid." + name for name in
              ["scorer_optimal", "prices_eq", "grid_optimal", "roundtrip", "no_regression"]},
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(module, inherited):
    text = subprocess.check_output(["lake", "env", "lean", module + ".lean"],
                                   text=True)
    print(text, end="")
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    if {k for k, _ in entries} != EXPECTED[module] or "sorry" in text:
        raise SystemExit(f"Missing or unexpected proof report in {module}")
    allowed = set()
    for name, axioms in entries:
        extra = set(re.split(r",\s*", axioms.strip())) - ALLOWED
        if module == "Upstream":
            allowed.update(a for a in extra if "._native.bv_decide.ax_" in a)
            extra -= allowed
        elif module == "Audit":
            extra -= inherited
        if extra:
            raise SystemExit(f"{name} depends on {extra}")
    return allowed


if __name__ == "__main__":
    check("Segment", set())
    if sys.argv[1:] != ["Segment"]:
        inherited = check("Upstream", set())
        check("Audit", inherited)
        print(f"Upstream native bit-vector axioms allowed by name: {len(inherited)}")
