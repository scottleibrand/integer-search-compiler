"""Agent commands. scan never imports the target module."""
import argparse
import json
from pathlib import Path

from . import Suite, scan, build
from .catalog import ROWS, COMMANDS


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(required=True, dest='command')
    for name in ('catalog', 'scan', 'check'):
        cmd = sub.add_parser(name)
        cmd.add_argument('--plugin', action='append', default=[], type=Path)
        if name == 'scan':
            cmd.add_argument('paths', nargs='+')
            cmd.add_argument('--opportunities', action='store_true',
                             help='also show review-only expressions inside functions and methods')
            cmd.add_argument('--profile', help='trusted cProfile file')
        if name == 'check':
            cmd.add_argument("--fresh", action="store_true", help="bypass compiled worker cache")
            cmd.add_argument('--export', type=Path, help='new directory for standalone Lean source and receipt')
            cmd.add_argument('--only', nargs='+')
    args = p.parse_args()
    if args.command == 'catalog':
        result = dict(guarded=[dict(name=r.name, shared_intermediate=build.family(r), templates=str(r.model/'source.py'))
                               for r in build.plugins(args.plugin)],
                      explicit=[dict(name=k, entry=f, use=u, guide=d) for k,f,u,d in ROWS],
                      tools=[dict(command='python '+c+' --help', use=u, guide=d) for c,u,d in COMMANDS])
    elif args.command == 'scan':
        result = scan(args.paths, profile=args.profile, extra=args.plugin, opportunities=args.opportunities)
    else:
        with Suite(extra=args.plugin, only=args.only, strict=True, cache=not args.fresh) as s:
            result = s.report
            if args.export:
                args.export.mkdir()
                (args.export/'Guarded.lean').write_text(s.source)
                (args.export/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
