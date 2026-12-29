import argparse
import json
from . import read, check


def main():
    p = argparse.ArgumentParser()
    p.add_argument("snapshot")
    p.add_argument("plan", nargs="?")
    p.add_argument("--seconds", type=float, default=5)
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--peak-scale", type=int, help="round utilization up to 1/N (default: exact if it fits)")
    p.add_argument("--executable", action="store_true", help="require an order in which each move fits")
    p.add_argument("--explain", action="store_true", help="find the fewest limits to raise")
    p.add_argument("--lean", help="write a new Lean replay file")
    p.add_argument("--optimal", action="store_true",
                   help="with --lean, also prove as many objectives best as the search can")
    args = p.parse_args()
    if args.optimal and not args.lean:
        p.error("--optimal needs --lean")
    if args.explain and (args.plan or args.lean or args.executable or args.peak_scale is not None):
        p.error("--explain takes only --seconds and --workers")
    try:
        snapshot = read(args.snapshot)
        if args.plan:
            plan = read(args.plan)
            if args.executable and (not isinstance(plan, dict) or "steps" not in plan):
                p.error("--executable requires explicit steps when checking a supplied plan")
            result = check(snapshot, plan)
        else:
            import importlib.util
            if importlib.util.find_spec("ortools") is None:
                p.error("install isc-placement[solve] to search")
            from .solve import explain, propose
            if args.explain:
                result = explain(snapshot, args.seconds, workers=args.workers)
            else:
                result = propose(snapshot, args.seconds, workers=args.workers,
                                 peak_scale=args.peak_scale, executable=args.executable)
            plan = result.get("plan")
        if args.lean:
            from .proof import optimality, replay
            if args.optimal and plan is not None:
                source, result["proved_best"] = optimality(snapshot, plan)
            else:
                source = replay(snapshot, plan)
            with open(args.lean, "x", encoding="utf-8") as f:
                f.write(source)
    except (OSError, ValueError) as e:
        p.error(str(e))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
