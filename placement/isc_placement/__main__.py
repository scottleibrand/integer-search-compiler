import argparse
import json
from pathlib import Path
from . import read, check


def run_series(args, p, snapshot, spec):
    """The commands for a snapshot whose loads vary over time."""
    from .series import at_steps, check_series, nightly_series, propose_series, replays
    if args.explain or args.optimal:
        p.error("--explain and --optimal do not support time series yet")
    if args.nights and args.lean:
        p.error("--nights with --lean does not support time series yet")
    if args.plan:
        plan = read(args.plan)
        if args.executable and (not isinstance(plan, dict) or "steps" not in plan):
            p.error("--executable requires explicit steps when checking a supplied plan")
        result = check_series(snapshot, plan)
    else:
        solver_needed(p)
        result = propose_series(snapshot, args.seconds, workers=args.workers, peak_scale=args.peak_scale,
                                executable=args.executable or bool(args.nights), extra_moves=args.extra_moves)
        plan = result.get("plan")
    if args.nights and plan is not None:
        result["nights"] = nightly_series(snapshot, plan, spec, args.seconds)
    if args.lean:
        from .proof import replay, unordered
        if plan is not None:
            sources = replays(snapshot, plan)
        else:       # No plan at some time steps means none at all.
            part = at_steps(snapshot, result["time_steps_used"])
            try:
                sources = [args.executable and unordered(part) or replay(part)]
            except ValueError:
                if "end_percentiles" not in snapshot:
                    raise
                sources = []        # Only the percentiles rule plans out, and Lean cannot prove that yet.
                result["not_proved"] = "there is no Lean proof that no plan exists, as that takes the end_percentiles"
        result["lean_files"] = []
        for i, source in enumerate(sources):
            path = Path(args.lean)
            path = path.with_name(f"{path.stem}-{i+1}{path.suffix}") if i else path
            with open(path, "x", encoding="utf-8") as f:
                f.write(source)
            result["lean_files"].append(str(path))
    return result


def solver_needed(p):
    import importlib.util
    if importlib.util.find_spec("ortools") is None:
        p.error("install isc-placement[solve] to search")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("snapshot")
    p.add_argument("plan", nargs="?")
    p.add_argument("--seconds", type=float, default=5)
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--peak-scale", type=int, help="round utilization up to 1/N (default: exact if it fits)")
    p.add_argument("--executable", action="store_true", help="require an order in which each move fits")
    p.add_argument("--extra-moves", type=int, default=0, metavar="N",
                   help="with --executable, allow temporary stops that add up to N moves if there is no direct order")
    p.add_argument("--explain", action="store_true", help="find the fewest limits to raise")
    p.add_argument("--nights", metavar="SPEC", help="split the plan into nights, given a JSON file with minutes and window")
    p.add_argument("--fit", metavar="REQUESTS", help="judge whether each VM of a JSON file {name: VM} fits, on its own")
    p.add_argument("--new-hosts", metavar="FILE", help="find the fewest new hosts for a JSON file with host and requests")
    p.add_argument("--headroom", metavar="FILE", help="how much load has to go before every host is below a limit, and how many new hosts do it, for a JSON file with limits and host, either of which can be left out")
    p.add_argument("--spare", action="store_true", help="find the most hosts that can be emptied, and the moves for it")
    p.add_argument("--curve", type=int, metavar="N", help="find the best balance for each number of moves up to N")
    p.add_argument("--check-input", action="store_true", help="say whether the snapshot is valid, and warn of what looks wrong in it, such as limits of 0 or missing samples. Makes no plan, and exits with 1 if it is not valid")
    p.add_argument("--bound", action="store_true", help="find a balance score that no plan with up to max_moves moves gets below, within --seconds. With targets, also how many every plan misses and what meeting them costs at least. With --lean, also write the proof")
    p.add_argument("--lean", help="write a new Lean replay file")
    p.add_argument("--optimal", action="store_true",
                   help="with --lean, also prove as many objectives best as the search can")
    args = p.parse_args()
    if args.optimal and not args.lean:
        p.error("--optimal needs --lean")
    if args.explain and (args.optimal or args.executable or args.peak_scale is not None):
        p.error("--explain takes only a plan, --seconds, --workers and --lean")
    if args.nights and (args.explain or args.optimal):
        p.error("--nights does not take --explain or --optimal")
    if args.curve is not None and (args.plan or args.explain or args.nights or args.lean):
        p.error("--curve takes no plan, --explain, --nights or --lean. Check the plan of a row to get its Lean replay")
    if args.spare and (args.plan or args.explain or args.nights or args.optimal or args.fit or args.curve is not None):
        p.error("--spare takes no plan, --explain, --nights, --optimal, --fit or --curve")
    if args.new_hosts and (args.plan or args.explain or args.nights or args.optimal or args.fit or args.spare or args.curve is not None):
        p.error("--new-hosts takes no plan, --explain, --nights, --optimal, --fit, --spare or --curve")
    if args.check_input and (args.plan or args.explain or args.nights or args.optimal or args.fit or args.spare or args.new_hosts or args.headroom or args.bound or args.lean or args.executable or args.extra_moves or args.curve is not None):
        p.error("--check-input takes only a snapshot")
    if args.bound and (args.plan or args.explain or args.nights or args.optimal or args.fit or args.spare or args.new_hosts or args.headroom or args.executable or args.extra_moves or args.curve is not None):
        p.error("--bound takes only --seconds and --lean")
    if args.headroom and (args.plan or args.explain or args.nights or args.optimal or args.fit or args.spare or args.new_hosts or args.lean or args.curve is not None):
        p.error("--headroom takes only --seconds, --workers, --peak-scale and --extra-moves")
    if args.fit and (args.plan or args.explain or args.nights or args.optimal or args.curve is not None):
        p.error("--fit takes no plan, --explain, --nights, --optimal or --curve")
    try:
        snapshot = read(args.snapshot)
        if args.check_input:
            from .inputs import inspect
            result = inspect(snapshot)
            print(json.dumps(result, sort_keys=True))
            raise SystemExit(0 if result["valid"] else 1)
        if args.bound:
            solver_needed(p)
            from .leaving import Bounds
            from .relaxed import lower
            result, prices, path = {}, None, args.lean and Path(args.lean)
            if isinstance(snapshot, dict) and snapshot.get("targets"):
                balance = "balance" in (snapshot.get("objective") or {})
                bounds = Bounds(snapshot, args.seconds/2 if balance else args.seconds)
                result = bounds.report()
                if args.lean:
                    path = path.with_name(f"{path.stem}-targets{path.suffix}") if balance else path
                    with open(path, "x", encoding="utf-8") as f:
                        f.write(bounds.source())
                if not balance:
                    print(json.dumps(result, sort_keys=True))
                    return
            other, prices = lower(snapshot, args.seconds/2 if result else args.seconds)
            result |= other
            if args.lean:
                if prices is None:
                    p.error("no bound to prove. Try more --seconds")
                result["proved"] = str(prices.bound())
                with open(args.lean, "x", encoding="utf-8") as f:
                    f.write(prices.source())
            print(json.dumps(result, sort_keys=True))
            return
        if args.headroom:
            solver_needed(p)
            from .several import headroom
            spec = read(args.headroom)
            if type(spec) is not dict or spec.keys()-{"limits", "host"}:
                p.error("--headroom needs a file with limits, host, both or neither")
            print(json.dumps(headroom(snapshot, **spec, seconds=args.seconds, workers=args.workers, peak_scale=args.peak_scale, extra_moves=args.extra_moves), sort_keys=True))
            return
        if args.spare or args.new_hosts:
            solver_needed(p)
            options = dict(workers=args.workers, peak_scale=args.peak_scale, extra_moves=args.extra_moves)
            if args.spare:
                from .spare import sources, spare
                result = spare(snapshot, args.seconds, **options)
            else:
                from .several import host_sources, new_hosts
                spec = read(args.new_hosts)
                if type(spec) is not dict or spec.keys() != {"host", "requests"}:
                    p.error("--new-hosts needs a file with host and requests")
                result = new_hosts(snapshot, spec["requests"], spec["host"], seconds=args.seconds, **options)
            if args.lean:
                result["lean_files"] = []
                for i, source in enumerate(sources(snapshot, result) if args.spare else host_sources(snapshot, spec["requests"], spec["host"], result)):
                    path = Path(args.lean)
                    path = path.with_name(f"{path.stem}-{i+1}{path.suffix}")
                    with open(path, "x", encoding="utf-8") as f:
                        f.write(source)
                    result["lean_files"].append(str(path))
            print(json.dumps(result, sort_keys=True))
            return
        if args.fit:
            solver_needed(p)
            from .fit import fit_many, sources
            requests = read(args.fit)
            result = fit_many(snapshot, requests, args.seconds, workers=args.workers, peak_scale=args.peak_scale, extra_moves=args.extra_moves)
            for i, (k, row) in enumerate(result["requests"].items()) if args.lean else ():
                row["lean_files"] = []
                for j, source in enumerate(sources(snapshot, requests[k], row)):
                    path = Path(args.lean)
                    path = path.with_name(f"{path.stem}-{i+1}-{j+1}{path.suffix}")
                    with open(path, "x", encoding="utf-8") as f:
                        f.write(source)
                    row["lean_files"].append(str(path))
            print(json.dumps(result, sort_keys=True))
            return
        if args.curve is not None:
            solver_needed(p)
            from .curve import propose_curve
            print(json.dumps(propose_curve(snapshot, args.seconds, args.curve, workers=args.workers, peak_scale=args.peak_scale,
                                           executable=args.executable, extra_moves=args.extra_moves), sort_keys=True))
            return
        spec = args.nights and read(args.nights)
        from .series import timed
        if isinstance(snapshot, dict) and timed(snapshot):
            print(json.dumps(run_series(args, p, snapshot, spec), sort_keys=True))
            return
        if args.plan and not args.explain:
            plan = read(args.plan)
            if args.executable and (not isinstance(plan, dict) or "steps" not in plan):
                p.error("--executable requires explicit steps when checking a supplied plan")
            result = check(snapshot, plan)
        else:
            solver_needed(p)
            from .solve import explain, propose
            if args.explain:
                result = explain(snapshot, args.seconds, workers=args.workers,
                                 plan=read(args.plan) if args.plan else None)
            else:
                result = propose(snapshot, args.seconds, workers=args.workers,
                                 peak_scale=args.peak_scale, executable=args.executable or bool(args.nights),
                                 extra_moves=args.extra_moves)
            plan = result.get("plan")
        if args.nights and plan is not None:
            from .nights import nightly
            result["nights"] = nightly(snapshot, plan, spec, args.seconds)
        if args.lean:
            from .proof import explanation, nights_replay, optimality, replay, unordered
            source = None
            if args.explain:
                if plan is None:
                    p.error("no plan to replay")
                source, result["proved_fewest"] = explanation(snapshot, result)
            elif args.optimal and plan is not None:
                source, result["proved_best"], among = optimality(snapshot, plan)
                if among:
                    result["proved_best_among"] = "plans with a direct order"
            elif args.nights and plan is not None:
                if not result["nights"].get("nights"):
                    p.error("no nights to replay")
                source, result["nights"]["proved_fewest"] = nights_replay(snapshot, result["nights"], spec)
            elif (args.executable or args.nights) and plan is None:
                source = unordered(snapshot)
            if source is None and result.get("temporary"):
                from .proof import detour_replay
                source, result["proved_fewest_moves"] = detour_replay(snapshot, plan)
            if source is None:
                source = replay(snapshot, plan)
            with open(args.lean, "x", encoding="utf-8") as f:
                f.write(source)
    except (OSError, ValueError) as e:
        p.error(str(e))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
