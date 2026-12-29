"""Assemble a closed set of trusted Lean sources and compile the checked definitions."""
import ast
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import os
import platform
import re
import shutil
import subprocess
import sys

from .matcher import KNOWN, shape, normalized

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
        if metadata.get('api', 1) not in (1, 2):
            raise ValueError('unsupported plugin API version')
        base = metadata.get('replaces')
        if base is not None:
            if base not in BUILTINS:
                raise ValueError('unknown model')
            if any((root/f).exists() for f in ('source.py','Model.lean')):
                raise ValueError('replacement may not supply source or model')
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
            if p.model.parent == RULES:
                k=normalized(node)
                if result.setdefault(k,result[key]) != result[key]:
                    raise ValueError('ambiguous normalized template')
            found = True
        if not found:
            raise ValueError('no templates')
    return result


def family(plugin):
    """Every sharing plugin has its own namespace except the common rank table."""
    if not (plugin.rule/'Share.lean').is_file():
        return None
    if plugin.rule in (RULES/'ranks', RULES/'rank_limit'):
        return 'rank_table'
    return plugin.name if plugin.name != 'rank_table' else 'plugin:rank_table'


def shared_rule(plugin):
    if not family(plugin):
        return ''
    return (plugin.rule/'Share.lean').read_text() + """
def shared (memo : Sharing.Memo prepare) (r : Request) : Option Int :=
  if guard r then some (Sharing.read memo (demand r) (consume r) (fun _ => fast r))
  else none

theorem shared_eq (memo : Sharing.Memo prepare) : shared memo = attempt := by
  funext r
  unfold shared attempt
  split
  · rename_i h
    rw [Sharing.read_eq _ _ _ _ (consume_ok r h)]
  · rfl
"""


def generate(rules):
    chunks = [(ROOT/'Prelude.lean').read_text(), (ROOT/'Sharing.lean').read_text()]
    if any(p.model in (RULES/'ranks', RULES/'rank_limit') for p in rules):
        chunks.append((ROOT.parent/'finite/RankTail.lean').read_text().removeprefix('import Std'))
        chunks.extend(['namespace RankSDK', (ROOT/'RankModel.lean').read_text(),
                       (ROOT/'RankPrefix.lean').read_text(), (ROOT/'RankCorrection.lean').read_text(),
                       (ROOT/'RankShare.lean').read_text(),
                       'end RankSDK'])
    if any(p.rule == RULES/'rank_limit' for p in rules):
        from .rank_exact import periodic_core
        chunks.extend([(ROOT/'FixedMemo.lean').read_text(),
                       'namespace RankSDK', periodic_core(), 'end RankSDK'])
    checks = []
    if any((p.rule/'Check.lean').is_file() for p in rules):
        chunks.append((ROOT/'Bridge.lean').read_text().removeprefix('import Std'))
    groups = {}
    for i, p in enumerate(rules):
        path = p.rule/'Check.lean'
        if path.is_file():
            checks.append(i)
        if family(p):
            groups.setdefault(family(p), []).append(i)
        chunks += [f'namespace Opt{i}', (p.model/'Model.lean').read_text(),
                   (p.rule/'Rule.lean').read_text(), path.read_text() if path.is_file() else '', f"""
def attempt (r : Request) : Option Int :=
  if guard r then some (fast r) else none

theorem checked (r : Request) :
    (attempt r).getD (reference r) = reference r := by
  unfold attempt
  split
  · exact correct r ‹_›
  · rfl

#print axioms checked
{shared_rule(p)}
end Opt{i}"""]
    ids = range(len(rules))
    handlers = ' '.join(f'h{i}' for i in ids)
    normal = [f'Opt{i}.attempt' for i in ids]
    chunks.extend([f'def route ({handlers} : Request → Option Int) (i : Nat) : Request → Option Int :=',
                   '  match i with', *[f'  | {i} => h{i}' for i in ids],
                   '  | _ => fun _ => none', 'def dispatch := route ' + ' '.join(normal)])
    for i in ids:
        chunks.append(f"""
theorem dispatch{i} (r : Request) :
    (dispatch {i} r).getD (Opt{i}.reference r) = Opt{i}.reference r :=
  Opt{i}.checked r

#print axioms dispatch{i}
""")
    chunks.extend(['def verifyProposal (i : Nat) (r : Request) (x : Int) : Option Int :=',
                   '  match i with', *[f'  | {i} => Opt{i}.check r x' for i in checks],
                   '  | _ => none'] if checks else [
                       'def verifyProposal (_ : Nat) (_ : Request) (_ : Int) : Option Int := none'])
    for i in checks:
        chunks.append(f"""
theorem proposal{i} (r : Request) (x y : Int) (ok : verifyProposal {i} r x = some y) :
    y = Opt{i}.reference r := Opt{i}.check_sound r x y ok
#print axioms proposal{i}
""")
    chunks.append("""
def answer (run : Nat → Request → Option Int) (query : Option Call) : Option Int := do
  let c ← query
  match c.proposal with
  | none => run c.id c.args
  | some v => verifyProposal c.id c.args v

def runBatch (calls : List (Option Call)) : List (Option Int) × List (Nat × Nat × Nat) :=""")
    summaries, lemmas = [], []
    for members in groups.values():
        name = f'm{members[0]}'
        chunks += [f'  let {name} := Sharing.plan Opt{members[0]}.prepare calls fun c =>',
                   '    if c.proposal.isSome then none else match c.id with']
        for i in members:
            # Periodic queries use immutable interpolation tables and may have
            # billions of scores. Never plan a dense prefix on their behalf.
            admit = f'Opt{i}.guard c.args'
            if rules[i].rule == RULES/'rank_limit':
                admit += f' && !Opt{i}.usePeriod c.args'
            chunks.append(f'    | {i} => if {admit} then some (Opt{i}.demand c.args) else none')
            normal[i] = f'(Opt{i}.shared {name})'
            lemmas.append(f'Opt{i}.shared_eq')
        chunks.append('    | _ => none')
        summaries.append(f'({name}.rows.size, {name}.uses, {name}.units)')
    chunks.append('  (calls.map (answer (route ' + ' '.join(normal) + ')), [' + ', '.join(summaries) + '])')
    chunks.extend(['theorem shared_answers (calls : List (Option Call)) :',
                   '    (runBatch calls).1 = calls.map (answer dispatch) := by',
                   '  simp only [runBatch, dispatch, ' + ', '.join(lemmas) + ']' if lemmas else '  rfl',
                   '#print axioms shared_answers', (ROOT/'Worker.lean').read_text()])
    return '\n'.join(chunks)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate(report):
    for name in report['statements']:
        pattern = rf"^'{name}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
        reports = re.findall(pattern, '\n'.join(report['proofs']), re.M)
        if len(reports) != 1 or (reports[0] and not set(reports[0].split(', ')) <= AXIOMS):
            raise RuntimeError(f'missing or unapproved axioms for {name}: {reports}')


def compile_worker(folder, rules, source, lean, cache=True):
    from finite.cache import _root, _exclusive, _regular, _identity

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
    lib = prefix/'lib/lean'
    shared = lib/'libleanshared.so'
    cc = shutil.which('cc')
    if sys.platform.startswith('linux') and shared.exists() and cc:
        flags = [cc, '-O2', '-I', str(prefix/'include'), 'Guarded.c', '-L', str(lib),
                 f'-Wl,-rpath,{lib}', '-lleanshared', '-o', 'worker']
    else:
        flags = [str(prefix/'bin/leanc'), '-O2', 'Guarded.c', '-o', 'worker']
    statements = [f'dispatch{i}' for i in range(len(rules))]
    checks = {}
    files = {}
    families = {}
    for i,p in enumerate(rules):
        paths = [p.model/'source.py',p.model/'Model.lean',p.rule/'Rule.lean']
        if (p.rule/'Check.lean').is_file():
            paths.append(p.rule/'Check.lean')
            checks[p.name] = f'proposal{i}'
        if family(p):
            paths.append(p.rule/'Share.lean')
            families.setdefault(family(p), []).append(p.name)
        files[p.name] = {f.name:digest(f.read_bytes()) for f in paths}
    meta = dict(api=2, lean=version, sha256=digest(source.encode()), files=files,
                plugins=[p.name for p in rules], checks=checks,
                flags=[s.replace(str(prefix), '$LEAN_PREFIX') for s in flags],
                sharing=families, family_order=list(families),
                statements=statements+list(checks.values())+['shared_answers'], target=platform.platform())
    key = digest(json.dumps([meta, flags, _identity(lean), _identity(flags[0]), _identity(shared),
                             digest(Path(__file__).read_bytes()),
                             [os.environ.get(k) for k in ('CPATH','LIBRARY_PATH','LEAN_PATH','ISC_CACHE_TAG')]],
                            sort_keys=True).encode())
    worker = folder/'worker'

    def compile_fresh():
        (folder/'Guarded.lean').write_text(source)
        log = run([lean, '-j2', '-DwarningAsError=true', '-c', 'Guarded.c', 'Guarded.lean'])
        report = dict(meta, proofs=log.strip().splitlines(), cache_hit=False)
        validate(report)
        run(flags)
        report['binary'] = digest(worker.read_bytes())
        return report

    try:
        root = _root(cache)
    except OSError:
        if cache is not True or os.getenv("ISC_CACHE_DIR"):
            raise
        root = None
    if root is None:
        return compile_fresh()
    # Trusted same-user cache. Copy verified bytes into a fresh private directory.
    path = root/f'guard-{key}'
    receipt = path.with_suffix('.json')
    with _exclusive(root):
        try:
            if _regular(path) and _regular(receipt):
                saved = json.loads(receipt.read_text())
                binary = path.read_bytes()
                if (all(saved.get(k)==v for k,v in meta.items()) and
                        saved['binary']==digest(binary)):
                    validate(saved)
                    worker.write_bytes(binary)
                    worker.chmod(0o700)
                    return dict(saved,cache_hit=True)
        except (OSError, KeyError, TypeError, ValueError, AttributeError, RuntimeError):
            pass
        report = compile_fresh()
        from tempfile import TemporaryDirectory
        with TemporaryDirectory(dir=root) as tmp:
            for dst, data in [(path, worker.read_bytes()), (receipt, json.dumps(report).encode())]:
                temp = Path(tmp)/'new'
                temp.write_bytes(data)
                temp.replace(dst)
        entries = [f for f in root.glob("guard-*.json") if _regular(f) and
                   re.fullmatch(r"guard-[0-9a-f]{64}\.json", f.name) and f != receipt]
        for old in sorted(entries, key=lambda f:f.stat().st_mtime_ns, reverse=True)[31:]:
            old.with_suffix('').unlink(missing_ok=True)
            old.unlink(missing_ok=True)
        return report
