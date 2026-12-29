"""Rediscover the weighted cases. Run with PYTHONPATH=. from placement/."""
import argparse
from pathlib import Path

from ortools.linear_solver import pywraplp
from ortools.sat.python import cp_model

from bench_vectorpack import archive, instance, snapshot, verify
from isc_placement.packing import patterns, weighted, suggest_pair


def prices(items, cap):
    """Generate a subset of LP rows. The integer replay checks omitted rows."""
    solver = pywraplp.Solver.CreateSolver("GLOP")
    variables = [solver.NumVar(0, 1, "") for _ in items]
    solver.Maximize(sum(variables))
    size = list(map(sum, items))
    if min(size) <= 0:
        raise ValueError("expected strictly positive total sizes")
    for _ in range(200):
        if solver.Solve() != solver.OPTIMAL:
            raise RuntimeError("no LP prices")
        values = [x.solution_value() for x in variables]
        ids = sorted((i for i, x in enumerate(values) if x > 1e-7),
                     key=lambda i: -values[i]/size[i])
        found = []

        def visit(room, start, path, weight):
            if weight > 1+1e-6:
                found.append(path)
                return
            for j in range(start, len(ids)):
                i = ids[j]
                if weight+sum(room)*values[i]/size[i] < 1.00000001:
                    break
                rest = tuple(c-x for c, x in zip(room, items[i]))
                if min(rest) >= 0:
                    visit(rest, j+1, path+[i], weight+values[i])
                if len(found) > 1000:
                    return

        visit(cap, 0, [], 0)
        if not found:
            return [max(0, round(v*10**7)) for v in values]
        for path in found:
            row = solver.RowConstraint(0, 1, "")
            for i in path:
                row.SetCoefficient(variables[i], 1)
    raise TimeoutError("LP row generation limit")


def cover(items, cap, weights, k, maximum, seconds):
    floor = sum(weights)-(k-1)*maximum
    candidates = [p for p in patterns(items, cap, budget=10_000_000)
                  if sum(weights[i] for i in p) >= floor]
    model = cp_model.CpModel()
    columns = [[] for _ in items]
    y = [model.new_bool_var("") for _ in candidates]
    for var, pattern in zip(y, candidates):
        for i in pattern:
            columns[i].append(var)
    for column in columns:
        model.add_exactly_one(column)
    model.add(sum(y) == k)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.cp_model_presolve = False
    status = solver.solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    bins = [None]*len(items)
    chosen = (p for var, p in zip(y, candidates) if solver.value(var))
    for h, pattern in enumerate(chosen):
        for i in pattern:
            bins[i] = h
    verify(items, cap, bins, k)
    return bins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path)
    parser.add_argument("--seconds", type=float, default=15, help="per CP-SAT solve")
    args = parser.parse_args()
    with archive("New", args.archives) as a:
        for n in (40, 60):
            for i in range(10):
                name = f"class6_{n}_10_{i}"
                cap, items = instance(a, "New", name, n)
                w = prices(items, cap)
                receipt = weighted(snapshot(items, cap, n),
                                   {str(j): x for j, x in enumerate(w)}, budget=10_000_000)
                k = receipt["minimum_hosts_lower"]
                bins = cover(items, cap, w, k, receipt["per_host"], args.seconds)
                if bins is None:
                    evidence = suggest_pair(snapshot(items, cap, k), seconds=30, max_pairs=780,
                                            budget=10_000_000)
                    if evidence:
                        k = evidence["minimum_hosts_lower"]
                        bins = cover(items, cap, w, k, receipt["per_host"], args.seconds)
                print(name, k, bins if bins else "no witness at bound", flush=True)


if __name__ == "__main__":
    main()
