"""How many hosts could be switched off, and which moves empty them."""
from time import monotonic

from . import Model, digest, require


def spare(snapshot, seconds=60, **options):
    """Search for the largest `retire` that has a plan in a working order.

    If n hosts can be emptied then so can n-1, since the plan for n does that too. So one number without a plan rules out
    every higher one. options are those of propose().
    """
    from .series import at_steps, propose_series, timed
    from .solve import propose, shortage
    require("retire" not in snapshot, "leave out retire, as this looks for it")
    began, series = monotonic(), timed(snapshot)
    until = began+seconds
    small = at_steps(snapshot, {0}) if series else snapshot
    m = Model(small)
    require(not m.pools, "spare does not support pools")
    require(not any(aim.guest for aim in m.balance.values()), "a guest does not support retire")
    run = propose_series if series else propose
    low, high, plans, blocked, hard, tried = -1, len(m.hosts)-1, {}, None, set(), []
    plain = {k: x for k, x in small.items() if k != "host_failure"}
    while high > 0:         # Totals alone rule out most numbers at once.
        cert = shortage(plain | dict(retire=high))
        if not cert:
            break
        high -= 1
        blocked = dict(status="infeasible", shortage=cert)

    def attempt(n, share):
        nonlocal low, high, blocked
        found = run(snapshot | dict(retire=n), max(0, share), executable=True, **options)
        tried.append(n)
        if "plan" in found:
            # Some of the hosts that a plan leaves may be empty too.
            plans[n], low = found, max(low, n)
        elif found["status"].startswith("infeasible"):
            high, blocked = min(high, n-1), found
        else:
            hard.add(n)
    while low < high and monotonic() < until:
        left = until-monotonic()
        open_ = [n for n in range(low+1, high+1) if n not in hard]
        if not open_:
            attempt(low+1, left)        # Every number left was too hard before, so spend the rest on the nearest.
            if low+1 in hard:
                break
            continue
        top = min(hard)-1 if hard and min(hard) > low+1 else high
        attempt(max(low+1, (low+1+top+1)//2), left/3)
    out = dict(snapshot_sha256=digest(snapshot), hosts=max(low, 0), at_most=max(high, 0), proven=low == high, tried=sorted(set(tried)),
               seconds=round(monotonic()-began, 3))
    if low < 0:
        return out | dict(status="infeasible" if high < 0 else "unknown", reason=blocked.get("reason", "") if high < 0 else "time ran out")
    found = plans[low]
    out.update(status="feasible", retired=found["plan"]["retired"], moves=found["receipt"]["moves"], plan=found["plan"], receipt=found["receipt"],
               lowest_cost=any(row["name"] == "cost" and row["proven"] for row in found.get("objectives", ())))
    if low == high and blocked:     # Otherwise one host has to stay for the VMs.
        out["certified"] = blocked["status"] == "infeasible"
        if "reason" in blocked:
            out["reason"] = blocked["reason"]
    return out


def sources(snapshot, result):
    """Lean files: the plan passes, and one more host is impossible if Lean finds a proof of that."""
    from .proof import replay
    from .series import replays, timed
    if "plan" not in result:
        return []
    series, part = timed(snapshot), snapshot | dict(retire=result["hosts"])
    out = list(replays(part, result["plan"])) if series else [replay(part, result["plan"])]
    if result["proven"] and result["hosts"]+1 < len(snapshot["hosts"]) and not series:
        try:
            out.append(replay(snapshot | dict(retire=result["hosts"]+1)))
        except (ValueError, TimeoutError):
            pass
    return out
