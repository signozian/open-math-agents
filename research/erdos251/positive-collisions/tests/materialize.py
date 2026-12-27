"""Emit one closed theorem for each divisor used in a local Lucas tree."""
from pathlib import Path
import json,sys
import os
os.chdir(Path(__file__).resolve().parent.parent)
data={}
for name in ('second','witness'):
    t=json.loads(Path('tests',name+'.json').read_text())
    for k,v in t['certificates'].items():
        p=int(k)
        assert p not in data or v==data[p]
        data[p]=v
ps=sorted(data)
names=['ProofTree'+chr(65+i) for i in range(6)]
limits=[0,300,1250,2200,3150,4100,len(ps)]
assert len(ps)==5010
def trees(base,data,ps,names,limits):
    for j,m in enumerate(names):
        prev=names[j-1] if j else base
        lines=[f'import {prev}', '', '/-!', 'Local Lucas certificates, evaluated as natural-number equalities.',
               'Each factor refers to an earlier primality theorem. The finite data',
               'can be regenerated from the stored JSON certificates.', '-/',
               'namespace Collision251.Lucas', '']
        for p in ps[limits[j]:limits[j+1]]:
            a,fac=data[p]
            expr='nil'
            for q,times in reversed(fac):
                assert q<p
                name='Nat.prime_two' if q==2 else f'prime{q}'
                for _ in range(times):
                    expr=f'(step {name} {expr})'
            lines+=['set_option maxRecDepth 4096 in',f'theorem prime{p} : Nat.Prime {p} :=',
                    f'  certified {p} {a} {expr} (by rfl)','']
        lines+=['end Collision251.Lucas',f'#print axioms Collision251.Lucas.prime{p}']
        s='\n'.join(lines)+'\n'
        out=Path('lean',m+'.lean')
        if '--write' in sys.argv:out.write_text(s)
        else: assert out.read_text()==s
        print(m,p,len(s))

trees('PrimeTrees',data,ps,names,limits)

gaps=json.loads(Path('tests/divisors.json').read_text())
def run(part,base,xs,ds):
    assert len(xs)==256 and len(ds)==xs[-1]-xs[0]+1
    mod='Run'+part
    lines=['import PrimeTrail','import '+base,'','/-!',
      'Consecutive prime labels. Each step contains a proper divisor for',
      'every intervening integer, from the smaller prime plus one up',
      'to the larger prime minus one. The labels themselves have Lucas proofs.',
      '-/','namespace Collision251.'+part,'open Collision251.Lucas','']
    for i in reversed(range(len(xs))):
        x=xs[i]
        rest=f'labels{i+1}' if i+1<len(xs) else '[]'
        lines+=[f'def labels{i} : List ℕ := {x} :: {rest}','']
        goal=f'theorem run{i} : Trail {x} labels{i} :='
        if i+1<len(xs):
            y=xs[i+1]
            div=ds[x-xs[0]+1:y-xs[0]]
            assert len(div)==y-x-1 and all(1<d<x+idx+1 and not (x+idx+1)%d for idx,d in enumerate(div))
            lines+=['set_option maxRecDepth 4096 in',goal,
              f'  prepend prime{x} run{i+1}', '    ['+', '.join(map(str,div))+'] rfl (by rfl)','']
        else:lines+=[goal,f'  singleton_trail prime{x}','']
    lines+=[f'end Collision251.{part}',f'#print axioms Collision251.{part}.run0']
    s='\n'.join(lines)+'\n'
    out=Path('lean',mod+'.lean')
    if '--write' in sys.argv:out.write_text(s)
    else: assert out.read_text()==s
    print(mod,len(s))

for prefix,key in [('Outer','witness'),('Inner','second')]:
    t=json.loads(Path('tests',key+'.json').read_text())
    for u,side in enumerate(('left','right')):
        xs=t[side]
        ds=gaps[key][u]
        part=prefix+side.title()
        run(part,'ProofTreeF',xs,ds)

extra={int(p):a for p,a in json.loads(Path('tests/additional.json').read_text()).items()}
assert len(extra)==10
lines=['import ProofTreeF', '', '/-! Extra factors for the lower end of the rank bracket. -/', 'namespace Collision251.Lucas','']
known=set(data)|{2}
for p in sorted(extra):
    assert p not in known
    a,fac=extra[p]
    expr='nil'
    for q,times in reversed(fac):
        assert q<p and q in known
        name='Nat.prime_two' if q==2 else f'prime{q}'
        for _ in range(times):expr=f'(step {name} {expr})'
    lines+=['set_option maxRecDepth 4096 in',f'theorem prime{p} : Nat.Prime {p} :=',
            f'  certified {p} {a} {expr} (by rfl)','']
    known.add(p)
lines+=['end Collision251.Lucas',f'#print axioms Collision251.Lucas.prime{p}']
s='\n'.join(lines)+'\n'
out=Path('lean/ExtraPrimes.lean')
if '--write' in sys.argv:out.write_text(s)
else:assert out.read_text()==s
print('ExtraPrimes',p,len(s))

x=json.loads(Path('tests/extension.json').read_text())
cs={int(k):v for k,v in x['certificates'].items()}
assert len(cs)==8321 and not set(cs)&known
ns=['ExtendedTree'+chr(65+i) for i in range(9)]
trees('ExtraPrimes',cs,sorted(cs),ns,[950*i for i in range(9)]+[len(cs)])
ys=x['labels']
ds=x['divisors']
assert len(ys)==2049 and len(ds)==ys[-1]-ys[0]+1
for i in range(8):
    vs=ys[1+256*i:1+256*(i+1)]
    run('Extend'+chr(65+i),ns[-1],vs,ds[vs[0]-ys[0]:vs[-1]-ys[0]+1])

def word(xs):
    v=0
    for x in xs:v=2*v+x
    return v

first=json.loads(Path('tests/second.json').read_text())['left']
assert first[-1]==ys[0]
seq=first+ys[1:]
parts=['InnerLeft']+['Extend'+chr(65+i) for i in range(8)]
lines=['import WordSpans']+['import Run'+n for n in parts]+['',
    '/-!', 'The complete 2304-label word, assembled in nine short spans.',
    'Every junction is checked against its list of proper divisors.','-/',
    'namespace Collision251.LongRun','']
for i,name in enumerate(parts):
    chunk=seq[256*i:256*(i+1)]
    lines+=['set_option maxRecDepth 4096 in',
      f'theorem part{i} : Span {chunk[0]} {chunk[-1]} 255',
      f'    {word(chunk)} :=',
      f'  {name}.run0.span rfl rfl rfl','']
    if i>0:
        a,b=seq[256*i-1:256*i+1]
        div=ds[a-ys[0]+1:b-ys[0]]
        assert len(div)==b-a-1 and all(1<d<a+j+1 and not (a+j+1)%d for j,d in enumerate(div))
        prev='part0' if i==1 else f'union{i-1}'
        lines+=['set_option maxRecDepth 4096 in',
          f'theorem union{i} : Span {seq[0]} {chunk[-1]} {256*(i+1)-1}',
          f'    {word(seq[:256*(i+1)])} :=',
          f'  {prev}.join part{i} ['+', '.join(map(str,div))+'] rfl rfl','']

lines+=['end Collision251.LongRun','#print axioms Collision251.LongRun.union8']
s='\n'.join(lines)+'\n'
out=Path('lean/LongRun.lean')
if '--write' in sys.argv:out.write_text(s)
else:assert out.read_text()==s
print('LongRun',seq[0],seq[-1],len(s))
