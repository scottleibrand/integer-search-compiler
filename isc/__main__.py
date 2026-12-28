"""Agent commands. scan never imports the target module."""
import argparse
import json
import sys
from subprocess import TimeoutExpired
from pathlib import Path

from . import Suite, scan, build, emit
from .catalog import ROWS, COMMANDS


def run_emit(args):
    shown, loops, declined = [], [], []
    for path in emit.files(args.paths):
        try:
            with open(path, encoding='utf-8', newline='') as stream:
                source = stream.read()
            if '\r' in source:
                raise ValueError('expected Unix line endings')
            new, good, bad = emit._prepare(source, function=args.function, int_only=args.int_only,
                                           proof_pending=args.prove)
        except (SyntaxError, UnicodeDecodeError, ValueError) as why:
            print(f'{path}: skipped, {why}', file=sys.stderr)
            continue
        declined += [f"{path}:{r['line']}: {r['function']}: {r['reason']}" for r in bad]
        loops += [g.loop for g in good]
        if good:
            shown.append(emit.diff(source, new, path) if args.diff else emit.functions(new, good)+'\n')
    if args.explain or args.function:
        print(*declined, sep='\n', end='\n' if declined else '', file=sys.stderr)
    if args.prove and loops:
        try:
            emit.prove(loops)
        except (OSError, RuntimeError, TimeoutExpired) as why:
            sys.exit(f'No output. {why}')
    if args.export and loops:
        try:
            with args.export.open('x', encoding='utf-8') as out:
                out.write(emit.certificate(loops))
        except OSError as why:
            sys.exit(f'Cannot create proof file: {why}')
    print(('' if args.diff else '\n\n').join(shown), end='')
    checked = ', proved by Lean' if args.prove and loops else ''
    if any(loop.probed for loop in loops):
        checked += f', {sum(loop.probed for loop in loops)} large-range probes'
    print(f'{len(loops)} rewritten{checked}, {len(declined)} declined', file=sys.stderr)
    if not loops:
        sys.exit(1)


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
    cmd = sub.add_parser('emit', help='print loops rewritten as plain Python')
    cmd.add_argument('paths', nargs='+')
    cmd.add_argument('--function', help='name or qualified name')
    cmd.add_argument('--diff', action='store_true', help='print a patch instead of the functions')
    cmd.add_argument('--int-only', action='store_true', help='drop the type check and the original loop')
    cmd.add_argument('--explain', action='store_true', help='say why other loops were left alone')
    cmd.add_argument('--prove', action='store_true', help='print nothing unless Lean proves every rewrite')
    cmd.add_argument('--export', type=Path, help='write the Lean source to this file')
    args = p.parse_args()
    if args.command == 'emit':
        return run_emit(args)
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
