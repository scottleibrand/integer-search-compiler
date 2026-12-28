from finite.guarded import prepare
from itertools import product
from unittest.mock import patch

# Modern variant requires storage if logging is enabled. Legacy requires logging.
source = '(not x[1] or x[2]) if x[0] else x[1]'
port = [[-2,3]]
query, proof = prepare(source, 4, (True,), port)
assert query((True,)) == 6
assert query((False,)) == 4
assert query(()) == 10
assert query((True,True)) == 2
for n in range(5):
    for bits in product((False,True), repeat=n):
        expected = sum(eval(source,{},dict(x=bits+tail))
                       for tail in product((False,True), repeat=4-n))
        assert query(bits)==expected
with patch('builtins.eval', side_effect=RuntimeError):
    assert query((True,)) == 6
    try:
        query((1,))
    except RuntimeError:
        pass
    else:
        raise AssertionError('non-Boolean bypassed fallback')
for guard, candidate in [((),port), ((True,),[[2,-3]])]:
    try:
        prepare(source,4,guard,candidate)
    except ValueError as err:
        assert 'certificate rejected' in str(err), err
    else:
        raise AssertionError('accepted incorrect rewrite')
with patch('finite.guarded.count',return_value=7):
    try:
        prepare(source,4,(True,),port)
    except ValueError as err:
        assert 'certificate rejected' in str(err), err
    else:
        raise AssertionError('accepted incorrect count')
for bad in ['f(x)', 'x[-1]', 'x[4]', 'x[True]', 'x[0] + 1']:
    try:
        prepare(bad,4,(),[])
    except ValueError as err:
        assert 'unsupported' in str(err)
    else:
        raise AssertionError(bad)
assert prepare("not x[1] or x[2]",10,(),port)[0](()) == 768
assert prepare("True",2,(),[])[0](()) == 4
print('Guarded proof, all 31 prefix queries, fallback and rejection tests passed')
