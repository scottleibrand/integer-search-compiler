"""Direct VPSolver arc-flow control. Run with PYTHONPATH=. from placement/."""
import argparse
from pathlib import Path
from subprocess import run, DEVNULL
from tempfile import TemporaryDirectory

from ortools.linear_solver.python import model_builder as mb

from bench_vectorpack import archive

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("executables", type=Path)
p.add_argument("--archives", type=Path)
p.add_argument("--seconds", type=float, default=5.0)
p.add_argument("--only", nargs="+", help="restrict to selected case names")
args = p.parse_args()
with archive("New", args.archives) as a, TemporaryDirectory() as root:
    src, graph, model = (Path(root)/("case."+s) for s in ("vbp", "afg", "mps"))
    for size in (20, 40, 60):
        for i in range(10):
            name = f"class6_{size}_10_{i}"
            if args.only and name not in args.only:
                continue
            with a.extractfile(f"New_instances_multidim/class6/{name}.vbp") as f:
                src.write_bytes(f.read())
            run([args.executables/"vbp2afg", src, graph], check=True, stdout=DEVNULL)
            run([args.executables/"afg2mps", graph, model], check=True, stdout=DEVNULL)
            m = mb.Model()
            if not m.import_from_mps_file(str(model)):
                raise ValueError(name)
            s = mb.Solver("scip")
            s.set_time_limit_in_seconds(args.seconds)
            status = s.solve(m)
            print(name, status.name, s.best_objective_bound, s.objective_value, flush=True)
