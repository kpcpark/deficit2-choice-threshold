import re
from pathlib import Path
def parse(file):
    return {name:{x.strip() for x in body.split(',')} for name, body in
            re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",
                      Path(file).read_text(), re.S)}
a, b = parse('audit.log'), parse('original.log')
common = {'propext', 'Classical.choice', 'Quot.sound'}
assert len(b) == 2 and all(a[k] == v for k,v in b.items())
p = 'XILONAI.FiniteTypeC.'
assert a[p+'type_C_at_threshold_all'] == a[p+'type_C_strict_outside_attaining']
for module in ['TypeCEqualityAbove18', 'TypeCEqualityAll', 'TypeCStrictOutside']:
    assert f'PASS: {module}\n' in Path('audit.log').read_text()
counts = {'XILONAI.LowCollision.type_C_at_threshold_above18': 8,
          p+'type_C_at_threshold_all':42, p+'type_C_strict_outside_attaining':42,
          **{'XILONAI.Transversals.'+k:0 for k in ['canonical_optimal',
              'e1RightFamily_optimal','e2RightFamily_optimal']}}
assert set(a) == set(counts)
for k,n in counts.items():
    assert {x for x in a[k] if 'native_decide' not in x} == common
    assert len(a[k]) == n+len(common)
    print(f'{k}: {n} native, 3 standard, no sorryAx')
