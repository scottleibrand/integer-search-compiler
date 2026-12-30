"""The best balance found for each number of moves."""
from fractions import Fraction
from time import monotonic

from . import check, digest, require
from .advice import explained


@explained
def propose_curve(snapshot, seconds=60, moves=10, **options):
    """Search with a limit of 1, 2, ... moves, up to `moves` or for the numbers in it.

    Return a row for each number of moves that buys something. min_gain does not limit the rows.
    It only decides which of them is `best`. Every plan passes check() on the snapshot itself.
    """
    from .series import accepted, check_series, propose_series, timed
    from .solve import Search, propose
    from . import Model
    goal = snapshot.get("objective", {})
    require("balance" in goal, "a curve needs a balance objective")
    counts = list(range(1, moves+1)) if type(moves) is int else sorted(set(moves))
    require(counts and all(type(n) is int and n > 0 for n in counts), "bad moves")
    series, until = timed(snapshot), monotonic()+seconds
    if "max_moves" in snapshot:
        counts = [n for n in counts if n < snapshot["max_moves"]]+[snapshot["max_moves"]]*(max(counts) >= snapshot["max_moves"] > 0)
    judge = check_series if series else check
    small = {k: x for k, x in snapshot.items()}
    if series:
        from .series import at_steps, bare
        small = at_steps(snapshot, {0})
    m = Model(small)
    weight, gain = Search(m, 1).weight, m.min_gain
    quickly = set()
    found = {}      # Moves -> (rank, plan, receipt, limit it is proved best for).

    def note(plan, receipt, proven=None):
        if series:
            plan = bare(snapshot, plan)
        n = receipt["moves"] if "sequence_moves" not in receipt else receipt["sequence_moves"]
        key = sum(weight[v] for v in receipt.get("unplaced", ())), Fraction(receipt["balance"]["end"]), receipt.get("sequence_cost", receipt.get("cost", receipt["moves"]))
        if n not in found or key < found[n][0]:
            found[n] = key, plan, receipt, proven
        elif proven and key == found[n][0]:
            found[n] = *found[n][:3], proven

    stay = dict(assign={v: h for v, h in m.current.items() if h is not None}, retired=[])
    try:
        note(stay, judge(snapshot, stay))
    except ValueError:
        pass
    if not found or None in m.current.values():
        counts.insert(0, 0)     # New VMs may fit without a move.
    last, tried, reason, lows = None, [], None, {}
    judged, free = None, snapshot | dict(objective=goal | dict(min_gain=0))
    accept = options.get("accept")
    # Good plans for every number of moves at once, to begin with.
    from .quick import quick, standstill
    if series:
        from .series import busiest, settle
        from .tape import Tape
        tape = Tape(free)
        judged = busiest(tape)
    fast, takers, still = standstill(free, tape.m if series else Model(free), tape if series else None)
    if still and (options.get("executable") or options.get("extra_moves") or accept or m.brim):
        counts = []
    for _, plan in quick(tape.m if series else Model(free), monotonic()+(until-monotonic())/6, tape if series else None, max(counts, default=0), q=fast) if counts else ():
        if monotonic() >= until-seconds/2:
            break
        if len(plan["steps"]) in found and len(plan["steps"]) in quickly:
            continue        # They come best first.
        try:
            plan = settle(snapshot, bare(snapshot, plan), tape, until) if series else plan
            receipt = judge(snapshot, plan)
        except (ValueError, TimeoutError):
            continue
        if accept and not accepted(accept, snapshot, plan, judged):
            continue
        note(plan, receipt)
        quickly.add(len(plan["steps"]))
    for i, n in enumerate(counts):
        left = until-monotonic()
        if left <= 0:
            break
        part = snapshot | dict(max_moves=n, objective=goal | dict(min_gain=0))
        begin = min((x for k, x in found.items() if k <= n), key=lambda x: x[0][:2], default=(None, None))[1]
        run = propose_series if series else propose
        last = run(part, left/(len(counts)-i), _start=begin and {k: begin[k] for k in ("assign", "retired", "steps") if k in begin}, **options)
        tried.append(n)
        aim = next(iter(last.get("objectives", ())), {})
        if aim.get("name") == "balance" and aim["at_least"] is not None:
            lows[n] = Fraction(aim["at_least"])
        if "plan" in last:
            note(last["plan"], judge(snapshot, last["plan"]), n if last["proven_optimal"] else None)
        elif last["status"].startswith("infeasible"):
            reason = last.get("reason")
    # The start of a long plan can be a good short one.
    for _, plan, *_ in sorted(found.values(), key=lambda x: x[0])[:1]:
        steps, at = plan.get("steps", []), dict(m.current)
        for k in range(1, len(steps)):
            if monotonic() >= until:
                break
            step = steps[k-1]
            if "swap" in step:
                a, b = step["swap"]
                at[a], at[b] = at[b], at[a]
            else:
                at[step["vm"]] = step["to"]
            short = dict(assign={v: h for v, h in at.items() if h is not None}, retired=plan["retired"], steps=steps[:k])
            try:
                receipt = judge(snapshot, short)
            except ValueError:
                continue
            if not accept or accepted(accept, snapshot, short, judged):
                note(short, receipt)
    rows, now = [], None
    for n in sorted(found):
        key, plan, receipt, proven = found[n]
        if now is not None and key[:2] >= now[:2]:
            continue
        row = dict(moves=n, cost=key[2], score=str(key[1]), balance=receipt["balance"]["resources"], plan=plan, receipt=receipt,
                   # Best for its number of moves only if no plan with as many could be better.
                   proven_optimal=proven is not None and proven >= n)
        low = max((x for k, x in lows.items() if k >= n), default=None)
        if low is not None:
            row["at_least"] = str(min(low, key[1]))
        if "unplaced" in receipt:
            row["unplaced"] = receipt["unplaced"]
        if now is not None and key[0] == now[0]:
            row["gain"] = str(now[1]-key[1])
        rows.append(row)
        now = key
    out = dict(status="feasible" if rows else "unknown", snapshot_sha256=digest(snapshot), curve=rows, tried=tried,
               seconds=round(seconds-(until-monotonic()), 3)) | takers
    if series:
        from .series import suspect
        out |= suspect(tape)
    if tried != counts:
        out["stopped"] = "time limit"
    if rows:
        out["best"] = min(rows, key=lambda x: (sum(weight[v] for v in x.get("unplaced", ())), Fraction(x["score"])+gain*x["cost"], x["cost"]))["moves"]
    elif reason:
        out.update(status=last["status"], reason=reason)
    if still and not counts:
        out.update(reason=still["reason"], status=still["status"])
        for row in rows:
            row["proven_optimal"] = True
    return out
