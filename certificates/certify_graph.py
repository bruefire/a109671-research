"""Emit a closed Lean proof for finite powers via a shared seed graph.

The generated code trusts no computed graph edge: each is checked using
`decide +kernel`, then passed through the proved boundaryType_step theorem.
"""
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent
graph=json.loads((HERE/'seed-graph-100000.json').read_text())
nodes={(x['p'],x['b'],x['d']):x for x in graph['nodes']}
targets=json.loads((HERE/'graph-power-witnesses.json').read_text())
needed=[];visited=set()
def visit(key,active=frozenset()):
    if key in visited:return
    if key in active:raise RuntimeError('cycle')
    node=nodes[key]
    if node['parent'] is not None:visit(tuple(node['parent']),active|{key})
    visited.add(key);needed.append(key)
for x in targets:visit((x['p'],x['b'],x['d']))
# Include the proof-friendly 17-seed, which is useful independently.
seed17=min((x for x in nodes.values() if x['p']==17),key=lambda x:x['cost'])
visit((seed17['p'],seed17['b'],seed17['d']))
names={key:f'certified_type_{i}' for i,key in enumerate(needed)}
path=HERE.parent/'FinitePowers.lean'
with path.open('w') as f:
    f.write('import SeedGraph\n\n/-! Generated finite certificates, independently checked by the Lean kernel.\n')
    f.write('This establishes only the listed finite exponents, not H2 for all exponents. -/\n')
    f.write('namespace A109671Research\nopen OeisA109671\n')
    f.write('set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n')
    for key in needed:
        p,b,d=key;x=nodes[key];name=names[key]
        f.write(f'\ntheorem {name} : BoundaryType {p} {b} {d} := by\n')
        if x['parent'] is None:
            f.write('  exact boundaryType_three\n')
        else:
            parent=tuple(x['parent']);j=x['m']-parent[2];k=x['offset']
            f.write(f'  exact boundaryType_step (j := {j}) (k := {k}) {names[parent]}\n')
            f.write('    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)\n')
    for x in sorted(targets,key=lambda x:x['exponent']):
        p,b,d=x['p'],x['b'],x['d'];j=x['m']-d;k=x['offset'];e=x['exponent']
        f.write(f'\ntheorem certified_power_{e} : ∃ n : ℕ, 0<n ∧ a n=2^{e} := by\n')
        f.write(f'  obtain ⟨n,hn,ha⟩ := {names[(p,b,d)]}.attains {j} {k} (by decide)\n')
        f.write(f'  have hc : (boundaryListRow {p} {b} ({j}+{d}) {k}).getD {k} 0=2^{e} := by decide +kernel\n')
        f.write('  exact ⟨n,hn,ha.trans hc⟩\n')
        f.write(f'#print axioms certified_power_{e}\n')
    exponents={x['exponent']for x in targets};top=0
    while top+1 in exponents:top+=1
    f.write(f'\ntheorem powers_two_through_{top} (e : ℕ) (he : e≤{top}) :\n')
    f.write('    ∃ n : ℕ, 0<n ∧ a n=2^e := by\n  interval_cases e\n')
    for e in range(top+1):f.write(f'  · exact certified_power_{e}\n')
    f.write(f'#print axioms powers_two_through_{top}\nend A109671Research\n')
print(json.dumps({'file':str(path),'seed_certificates':len(needed),'powers':len(targets),
                  'max_seed_window':max(nodes[key]['offset']+2**(key[2]+1)
                                        for key in needed if nodes[key]['parent'] is not None)}))
