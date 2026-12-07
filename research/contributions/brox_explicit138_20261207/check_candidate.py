#!/usr/bin/env python3
"""Bind reference rows to Version 22 and independently check the final polynomial."""
import json, math, subprocess, sys
from pathlib import Path
from collections import Counter
from hashlib import sha256
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
def load(path): return json.loads(path.read_text())
p=HERE/'computation/three_label_specified138_linear_20261207'
b=HERE/'computation/three_label_specified141_20261207'
v22=load(ROOT/'research/version22/construction/inputs/quadrics.json')
ref={r['name']:r for r in v22['residuals']}
def receiving_index(v):
    i=int(v[1:])
    return i+2 if i in (99,100) else i
for r in load(b/'reference_rows.json'):
    old=ref[r['name']]
    assert all(t['parameterPower']==0 for t in old['terms'])
    assert sorted((tuple(sorted(receiving_index(v) for v in t['vars'])),int(t['coeff'])) for t in r['terms'])==sorted((tuple(t['monomial']),int(t['coefficient'])) for t in old['terms'])
# Bind these exact rows in each subsequent system, including the final one.
for folder in [b,HERE/'computation/three_label_specified140_20261207',p]:
    system=load(folder/'system.json')
    names=system['coordinates']
    rows={r['name']:r for r in system['residuals']}
    for r in load(b/'reference_rows.json'):
        rr=rows[r['name']]
        assert all(t['parameterPower']==0 for t in rr['terms'])
        assert sorted((tuple(sorted(names.index(v)+1 for v in t['vars'])),int(t['coeff'])) for t in r['terms'])==sorted((tuple(t['monomial']),int(t['coefficient'])) for t in rr['terms'])
system=load(p/'system.json')
assert system['variables']==138 and system['input']==1 and system['coordinates'][0]=='x1'
assert len(system['coordinates'])==len(set(system['coordinates']))==138
assert len(system['residuals'])==116
coeff=Counter()
for r in system['residuals']:
    row=Counter()
    for t in r['terms']:
        m=tuple(t['monomial'])
        assert len(m)<=2 and all(1<=i<=138 for i in m) and m==tuple(sorted(m))
        assert t['parameterPower']==0
        row[m]+=int(t['coefficient'])
    for a,c in row.items():
        for b,d in row.items():
            coeff[tuple(sorted(a+b))]+=c*d
coeff={m:c for m,c in coeff.items() if c}
assert len(coeff)==2252 and max(map(len,coeff))==4
assert set().union(*(set(m) for m in coeff))==set(range(1,139))
assert math.gcd(*coeff.values())==1 and max(abs(c).bit_length() for c in coeff.values())==413
assert coeff[(1,1,1,1)]==1
expected={'variables':138,'terms':[{'monomial':list(m),'coefficient':str(c)} for m,c in sorted(coeff.items())]}
assert load(HERE/'polynomial.json')==expected
body=(p/'expanded-specified.txt').read_bytes()
assert len(body)==53652 and sha256(body).hexdigest()==load(p/'census.json')['sha256_expanded']
subprocess.run([sys.executable,'-B',str(ROOT/'docs/explicit-record/measure_plain_text.py'),str(HERE/'polynomial.json'),'--verify-text',str(p/'expanded-specified.txt')],check=True)
print('Independent expansion and 6 Version 22 reference rows: OK')
