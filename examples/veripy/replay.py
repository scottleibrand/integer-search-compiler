"""Run the integration and negative controls. Use VeriPy from a pinned checkout."""
import argparse
import json
from pathlib import Path
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
PYTHON = (HERE / "delayed.py").read_text()
PROOF = (HERE / "delayed.proofs.lean").read_text()


def verify(base, name, source, proof, status, functions, required=False):
    folder = base / name
    folder.mkdir()
    file = folder / "delayed.py"
    file.write_text(source)
    if proof:
        file.with_suffix(".proofs.lean").write_text(proof)
    log = folder / "result.json"
    cmd = [sys.executable, "-m", "veripy", "verify", str(file), "-o", str(folder),
           "--backend", "lean", "--json", str(log), "--time-limit", "120"]
    if required:
        cmd += ["--require-function", "delayed"]
    proc = sp.run(cmd)
    report, = json.loads(log.read_text())
    if (report["status"], report["functions"], proc.returncode) != (
            status, functions, {"ok": 0, "failed": 1, "spec-error": 2}[status]):
        raise RuntimeError((name, report["status"], report["functions"], report["failures"]))
    if status == "spec-error":
        if report["failures"][0]["function"] != "delayed":
            raise RuntimeError(report["failures"])
    elif status == "failed":
        if not any(f["region"] == "sidecar" and "change" in f["message"]
                   for f in report["failures"]):
            raise RuntimeError(report["failures"])
    else:
        audit = json.loads(Path(report["axiom_audit"]).read_text())
        names = [f + "_spec" for f in functions]
        if proof:
            names += ["source", "guarded_ok"]
            if "theorem sorted_ok " in proof:
                names += ["sorted_ok"]
        if not audit["ok"] or not all(
                any(msg.startswith("'" + n + "' ") for msg in audit["axiom_messages"])
                for n in names):
            raise RuntimeError(audit)
    return report["stub"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("workdir", type=Path, help="new empty output path")
    parser.add_argument("--patched", action="store_true")
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    out = args.workdir.resolve()
    out.mkdir(parents=True)
    unmarked = "".join(x for x in PYTHON.splitlines(True) if "#@" not in x)
    unrelated = ("#@ ensures result == x + 1\ndef bump(x: int) -> int:\n"
                 "    return x + 1\n\n" + unmarked)
    verify(out, "empty", unmarked, "", "ok", [])
    verify(out, "unrelated", unrelated, "", "ok", ["bump"])
    if args.patched:
        verify(out, "required", unrelated, "", "spec-error", ["bump"], True)
    partial = PROOF.split("def sortedCount")[0] + "\n#print axioms source\n#print axioms guarded_ok\n"
    verify(out, "partial", PYTHON, partial, "ok", ["delayed"])
    model = verify(out, "both", PYTHON, PROOF, "ok", ["delayed"], args.patched)
    strict = PYTHON.replace(">= y + x", "> y + x")
    verify(out, "stale", strict, PROOF, "failed", ["delayed"])
    diff = HERE / "strict.diff"
    (out / "delayed.proofs.lean").write_text(PROOF)
    sp.run(["git", "apply", str(diff)], check=True, cwd=out)
    updated = (out / "delayed.proofs.lean").read_text()
    verify(out, "repaired", strict, updated, "ok", ["delayed"])
    if args.bench:
        (out / "Timed.lean").write_text(Path(model).read_text() + (HERE / "Bench.lean").read_text())
        sp.run(["lean", "-j2", "-c", "Timed.c", "Timed.lean"], cwd=out, check=True)
        sp.run(["leanc", "-O3", "-o", "timed", "Timed.c"], cwd=out, check=True)
        with (out / "timings.json").open("w") as f:
            sp.run([sys.executable, str(HERE / "measure.py"), str(out / "timed")],
                   check=True, stdout=f)


if __name__ == "__main__":
    main()
