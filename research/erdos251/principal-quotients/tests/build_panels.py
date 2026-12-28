"""Produce the balanced digit checks and the short counterexample."""
from pathlib import Path
import sys
from build_word import generate

if not __debug__:
    raise SystemExit('Keep assertions enabled')

_, initial_word = generate(20, 16)
Q = 1 << 82025


def make(m, size, small, C, D, lim, ns, filename):
    word = initial_word*m
    u, v = (1, 0), (word//Q, 1)
    x, y = Q, word % Q
    assert word // Q == 4*m-1
    cols = [(u, v)]
    digits = []
    for _ in range(size):
        a,r = divmod(x,y)
        x,y = y,r
        u,v = v,(u[0]+a*v[0], u[1]+a*v[1])
        cols.append((u,v))
        digits.append(a)
        assert 1 <= a < 1 << 20
    assert v[1] > 1 << lim
    assert v[1]*word > Q*v[0]
    assert (u[1]+v[1])*(word+(m<<40)) < Q*(u[0]+v[0])
    short = cols[small][1]
    assert short[1].bit_length() == 28306
    assert short[1] == int(Path(__file__).with_name('witness.hex').read_text(), 16)
    assert (C-1)*28306*short[1]*(abs(short[1]*word-Q*short[0])+short[1]*(m<<40)) < Q
    print('Denominator bits',v[1].bit_length(),'digits',len(digits),'peak',max(digits))

    def row(s):
        (p,q),(r,t)=s
        return f'(({hex(p)},{hex(q)}),({hex(r)},{hex(t)}))'

    blocks = []
    pos, cost = 0, 0
    split = small+1
    while pos<size:
        end = pos
        limit = split if pos<split else size
        k = cols[pos][1][1].bit_length()-1
        start = cost
        while end<min(pos+4096,limit):
            a=digits[end]
            if a+2>C*(k+1) or cost+a+1+17>4*D*(k+1):
                break
            cost+=a+1
            end+=1
        assert end>pos
        n=(end-pos-1).bit_length()
        enc=sum(v << (20*j) for j,v in enumerate(digits[pos:end]))
        blocks.append((n,enc,k,cols[end],start,cost,end-pos,end))
        if end==split:
            pivot=len(blocks)
            pivot_cost=cost
        pos=end
    print('Panels',len(blocks),'pivot',pivot,'charge',pivot_cost,cost)
    out = [f'''import PackedRun

/-!
Balanced products of actual continued fraction digits. Each step
checks a whole panel in the kernel, including both price bounds.
Regenerate using the panel script in the tests directory.
-/
set_option Elab.async false
set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192
set_option maxHeartbeats 200000000

namespace Principal251
namespace {ns}

def seed : Basis := ((1,0),({4*m-1},1))
''']
    prev='seed'
    for i,(n,enc,k,U,z,y,j,end) in enumerate(blocks,1):
        name = 'finish' if end==size else 'pivot' if end==split else f'step{i}'
        out.append(f'''def {name} : Basis := {row(U)}

theorem segment{i} : Run {C} {D} {prev} {name} {z} {y} {j} := by
  exact packed_run {n} {hex(enc)} {k}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
''')
        prev=name

    def chain(lo, hi, title):
        out.append(f'theorem {title} := by')
        for i in range(lo,hi):
            remaining=blocks[hi-1][-1]-blocks[i-1][-1]
            out.append(f'  refine segment{i}.join (j:={remaining}) ?_')
        out.append(f'  exact segment{hi}\n')

    chain(1,pivot,f'early : Run {C} {D} seed pivot 0 {pivot_cost} {split}')
    chain(pivot+1,len(blocks),f'late : Run {C} {D} pivot finish {pivot_cost} {cost} {size-split}')
    out.append(f'''theorem full : Run {C} {D} seed finish 0 {cost} {size} := early.join late

theorem all : Covers {C} seed finish := full.covers
''')
    out.append(f'''
def sharp : Col := ({hex(short[0])},{hex(short[1])})

end {ns}
end Principal251
#print axioms Principal251.{ns}.early
#print axioms Principal251.{ns}.late
#print axioms Principal251.{ns}.full
#print axioms Principal251.{ns}.all
''')
    src='\n'.join(out)
    f=Path(__file__).resolve().parents[1]/'lean'/filename
    if sys.argv[1:]==['--write']:
        f.write_text(src)
    else:
        assert f.read_text()==src


make(1, 23938, 16441, 35, 11, 40990, "Panels", "PanelData.lean")
make(2, 23738, 16395, 18, 7, 40989, "Doubled", "DoubleData.lean")
