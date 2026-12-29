"""What the importers for Proxmox and OpenStack share."""
import argparse
import json
import shlex
import sys

from . import Model, read, require


class Notes:
    """Things a reader of the plan has to know, each with the VMs or hosts it is about."""
    def __init__(self):
        self.rows = {}

    def add(self, text, *who):
        self.rows.setdefault(text, []).extend(who)

    def lines(self):
        return [text+(f": {', '.join(sorted(set(who)))}" if who else "") for text, who in self.rows.items()]


def field(row, key, kind, what):
    require(type(row) is dict and key in row, f"{what} has no {key}")
    x = row[key]
    require(isinstance(x, kind) and type(x) is not bool, f"{what}: unexpected {key} {x!r}")
    return x


def finish(hosts, vms, offline=(), **more):
    out = dict(hosts=hosts, vms=vms, existing_violations="no_worse") | {k: x for k, x in more.items() if x}
    if offline:
        out["offline"] = sorted(offline)
    Model(out)
    return out


def moves(snapshot, result):
    """(VM, from, to) for each step of a result with a plan in a working order."""
    plan = result.get("plan", result)
    require("steps" in plan, "the plan has no steps. Search with --executable")
    at = {v: x.get("current") for v, x in snapshot["vms"].items()}
    out = []
    for step in plan["steps"]:
        require("vm" in step, "an exchange of two VMs at once has no command")
        v = step["vm"]
        out.append((v, at.get(v), step["to"]))
        at[v] = step["to"]
    return out


def script(snapshot, result, line, first=()):
    """Shell commands that carry out a plan one by one and stop at the first error."""
    out = ["#!/bin/sh", "# Collect the cluster again and make a new plan if anything has changed since.", "set -e", *first]
    for v, src, dst in moves(snapshot, result):
        out.append(f"# {json.dumps(v)} is new. Create it on {json.dumps(dst)}." if src is None else shlex.join(line(v, dst)))
    return "\n".join(out)+"\n"


def main(name, collect, convert, line, first=(), extra=()):
    p = argparse.ArgumentParser(prog=f"python -m isc_placement.{name}")
    sub = p.add_subparsers(dest="do", required=True)
    sub.add_parser("collect", help="read the cluster and print what it says. Changes nothing")
    c = sub.add_parser("convert", help="turn that into a snapshot. Notes go to stderr")
    c.add_argument("cluster")
    c.add_argument("--drain", action="append", default=[], metavar="HOST", help="a host that all VMs have to leave")
    for flag, more in extra:
        c.add_argument(flag, **more)
    s = sub.add_parser("commands", help="print the commands for a plan. Runs nothing")
    s.add_argument("snapshot")
    s.add_argument("result")
    args = vars(p.parse_args())
    try:
        do = args.pop("do")
        if do == "collect":
            print(json.dumps(collect(), indent=1, sort_keys=True))
        elif do == "convert":
            snapshot, notes = convert(json.load(open(args.pop("cluster"), encoding="utf-8")), **args)
            print(json.dumps(snapshot, indent=1, sort_keys=True))
            print("\n".join(notes), file=sys.stderr)
        else:
            print(script(read(args["snapshot"]), read(args["result"]), line, first), end="")
    except (OSError, ValueError, RuntimeError) as e:
        p.error(str(e))
