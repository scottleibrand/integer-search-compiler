"""Assemble a closed set of trusted Lean sources and compile the checked definitions."""
import ast
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

from .matcher import KNOWN, shape

ROOT = Path(__file__).resolve().parent
RULES = ROOT / 'rules'
BUILTINS = ('affine', 'threshold', 'pairs', 'ranks', 'rank_limit')
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


@dataclass(frozen=True)
class Plugin:
    name: str
    model: Path
    rule: Path


def plugins(extra=()):
    """Explicit paths only. An alternate rule inherits its built-in model unchanged."""
    result = {name: Plugin(name, RULES/name, RULES/name) for name in BUILTINS}
    for p in extra:
        root = Path(p).resolve()
        metadata = json.loads((root/'plugin.json').read_text())
        name = metadata['name']
        if not re.fullmatch('[a-z][a-z0-9_]*', name) or name in result:
            raise ValueError('invalid or duplicate plugin name')
        base = metadata.get('replaces')
        if base is not None:
            if base not in BUILTINS:
                raise ValueError('unknown model')
            model = result.pop(base).model
        else:
            model = root
        result[name] = Plugin(name, model, root)
    return list(result.values())


def templates(rules):
    result = {}
    for i, p in enumerate(rules):
        found = False
        for node in ast.parse((p.model/'source.py').read_text()).body:
            if isinstance(node, ast.ImportFrom):
                continue
            key = shape(node)
            if key is None or key in result:
                raise ValueError(f'{p.name}: unsupported or ambiguous template')
            local = {a.arg for a in node.args.args}
            body = ast.Module(body=node.body, type_ignores=[])
            local.update(x.id for x in ast.walk(body)
                         if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store))
            for x in ast.walk(body):
                if isinstance(x, ast.Name) and x.id not in local and x.id not in KNOWN:
                    raise ValueError(f'unknown template global: {x.id}')
                if isinstance(x, ast.Call) and (not isinstance(x.func, ast.Name)
                                               or x.func.id not in KNOWN or x.func.id in local):
                    raise ValueError('unsupported template call')
                if isinstance(x, (ast.Attribute, ast.Global, ast.Nonlocal, ast.Import, ast.ImportFrom,
                                  ast.Yield, ast.YieldFrom, ast.Lambda, ast.FunctionDef, ast.ClassDef)):
                    raise ValueError('unsupported template binding or effect')
            types = tuple(getattr(a.annotation, 'id', None) for a in node.args.args)
            if not types or not set(types) <= {'int','list'}:
                raise ValueError('annotate template arguments with int or list')
            result[key] = i, p.name, types
            found = True
        if not found:
            raise ValueError('no templates')
    return result


def generate(rules):
    chunks = [(ROOT/'Prelude.lean').read_text()]
    if any(p.model in (RULES/'ranks', RULES/'rank_limit') for p in rules):
        chunks.append((ROOT.parent/'finite/RankTail.lean').read_text().removeprefix('import Std'))
        chunks.extend(['namespace RankSDK', (ROOT/'RankModel.lean').read_text(),
                       (ROOT/'RankPrefix.lean').read_text(), 'end RankSDK'])
    cases = []
    for i, p in enumerate(rules):
        chunks += [f'namespace Opt{i}', (p.model/'Model.lean').read_text(),
                   (p.rule/'Rule.lean').read_text(), f"""
def attempt (r : Request) : Option Int :=
  if guard r then some (fast r) else none

theorem checked (r : Request) :
    (attempt r).getD (reference r) = reference r := by
  unfold attempt
  split
  · exact correct r ‹_›
  · rfl

#print axioms checked
end Opt{i}"""]
        cases.append(f'  | {i} => Opt{i}.attempt r')
    chunks.extend(['def dispatch (i : Nat) (r : Request) : Option Int :=\n  match i with',
                   *cases, '  | _ => none'])
    for i in range(len(rules)):
        chunks.append(f'''
theorem dispatch{i} (r : Request) :
    (dispatch {i} r).getD (Opt{i}.reference r) = Opt{i}.reference r :=
  Opt{i}.checked r

#print axioms dispatch{i}
''')
    chunks.append((ROOT/'Worker.lean').read_text())
    return '\n'.join(chunks)


def compile_worker(folder, rules, source, lean):
    def run(cmd):
        p = subprocess.run(cmd, cwd=folder, text=True, capture_output=True, timeout=120)
        log = p.stdout + p.stderr
        if p.returncode:
            raise RuntimeError(f'{cmd[0]} failed\n{log[-2200:]}')
        return log

    lean = shutil.which(str(lean))
    if not lean:
        raise FileNotFoundError('Lean missing')
    version = run([lean, '--version']).strip()
    prefix = Path(run([lean, '--print-prefix']).strip())
    (folder/'Guarded.lean').write_text(source)
    log = run([lean, '-j2', '-DwarningAsError=true', '-c', 'Guarded.c', 'Guarded.lean'])
    for i in range(len(rules)):
        reports = re.findall(rf"^'dispatch{i}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", log, re.M)
        if len(reports) != 1 or (reports[0] and not set(reports[0].split(', ')) <= AXIOMS):
            raise RuntimeError(f'missing or unapproved axioms for {rules[i].name}: {reports}')
    lib = prefix/'lib/lean'
    # Link dynamically on Linux to keep the worker small. Use Lean's driver elsewhere.
    if sys.platform.startswith('linux') and (lib/'libleanshared.so').exists() and shutil.which('cc'):
        run(['cc', '-O2', '-I', prefix/'include', 'Guarded.c', '-L', lib,
             f'-Wl,-rpath,{lib}', '-lleanshared', '-o', 'worker'])
    else:
        run([prefix/'bin/leanc', '-O2', 'Guarded.c', '-o', 'worker'])
    bindings = {p.name: hashlib.sha256((p.model/'source.py').read_bytes()).hexdigest()
                for p in rules}
    return dict(lean=version, template_sha256=bindings, sha256=hashlib.sha256(source.encode()).hexdigest(),
                plugins=[p.name for p in rules], proofs=log.strip().splitlines())
