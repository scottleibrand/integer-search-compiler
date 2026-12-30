"""Extract only the functions from a pinned local TheAlgorithms/Python checkout."""
import ast
import hashlib
import pathlib
import sys

for index, name in enumerate(('loop', 'formula'), 1):
    path = pathlib.Path(sys.argv[1]) / f'project_euler/problem_006/sol{index}.py'
    expected = ("42acd8bb03d9aeb1dab5e91dac97b8aa880c85203a11c9491b1588e6d7bc7b03",
                "71f64ac568c43ceda05b1ecba606ff2059db014394b46ff87747288afdc8b917")
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected[index - 1]:
        raise ValueError(f"unexpected upstream source {path}")
    fn, = [n for n in ast.parse(path.read_text()).body if isinstance(n, ast.FunctionDef)]
    assert fn.name == 'solution' and fn.args.defaults[0].value == 100
    fn.name = name
    fn.args.defaults = []
    fn.body = fn.body[1:]  # drop docstring
    print(ast.unparse(fn))
print("""
def repaired(n: int) -> int:
    if n < 0:
        return 0
    return formula(n)
""")
