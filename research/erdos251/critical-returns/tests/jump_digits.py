"""Rebuild both 3,800-place floors from the primes and check the proof inputs."""
from pathlib import Path
from math import gcd, isqrt
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')
root=Path(__file__).resolve().parents[1]
write=sys.argv[1:]==['--write']
N=1<<20
L=82025
Q=1<<L
M=1<<40988
T=Q//M
H=1<<38
digits=3800
R=10**digits


def word():
    data=bytearray(b'\x01')*N
    for i in range(2,isqrt(N-1)+1):
        if data[i]:
            data[i*i::i]=bytes(1+(N-1-i*i)//i)
    P=count=0
    for i in range(2,N):
        if data[i]:
            count+=1
            P=2*P+i
    assert count==L and 34*(L+2)**2+34*(L+2)+51<=H
    return P


def denominator(W,steps):
    x,y=Q,W%Q
    u,v=0,1
    for _ in range(steps):
        a,h=divmod(x,y)
        u,v=v,u+v*a
        x,y=y,h
    p=(v*W)//Q+1
    assert 0 < Q*p-W*v == y
    assert gcd(p,v)==1
    return p,v


def compute(P,m):
    W=P*m
    p,q=denominator(W,16441 if m==1 else 16395)
    assert q.bit_length()==28306
    assert M+q <= 1<<(40991-m)
    upper=Q*p-q*W
    lower=Q*p-q*(W+m*H)-T
    assert 0<lower<upper and 2*q*upper<Q
    lo=R*Q//(2*q*upper)
    hi=R*Q//(2*q*lower)
    assert lo==hi
    assert lo*2*q*upper <= Q*R <= (lo+1)*2*q*lower
    integer=str(lo)
    text=integer[:-digits]+'.'+integer[-digits:]+'\n'
    print(m,'floor starts',text[:57],'and ends',text.strip()[-16:])
    dest=root/'tests'/('standard.txt' if m==1 else 'pinned.txt')
    if write:
        dest.write_text(text)
    else:
        assert dest.read_text()==text
    return p,q,lo


def proof(n,name,lst,step,price,box):
    return f'''def {name}Floor : ℕ := {hex(n)}

theorem {name}_arc :
    Critical (-{step}) (deficit {step} {lst}.pivot.1) (-({lst}.pivot.1.1:ℤ)) {lst}.pivot.1.2 := by
  have h : Regular {lst}.seed := start_regular {3 if lst=="Panels" else 7}
  exact critical_upper {box} (by decide +kernel) ({lst}.early.regular h).1
    (by decide +kernel) (by decide +kernel)

theorem {name}_digits :
    ⌊(↑(10^3800:ℕ):ℝ)*factor {step} (deficit {step} {lst}.pivot.1) {lst}.pivot.1.2⌋₊ =
        {name}Floor := by
  exact decimal_guard (m:=2^40988) (t:=2^41037) {name}_arc {box} {price}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
'''


P=word()
p1,q1,n1=compute(P,1)
p2,q2,n2=compute(P,2)
assert q1==q2 and p2==2*p1
text='''import DecimalGuard

/-!
The scaled floors below concern actual suprema over every positive
length. Both checks use arithmetic through the first 82,025 primes
and a single length of two to the 40,988th power.
-/
noncomputable section
namespace Return251
open Principal251 Remote251

set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

'''+proof(n1,'first','Panels','classicalTotal','standard_price','precise_box')+'\n'+proof(n2,'second','Doubled','total','pinned_price','(twice_box precise_box)')+'''
theorem pinned_ratio_iff : (type_of% @Erdos251.erdos_251) ↔
    Irrational (factor total (2*jumpRadius) jumpTime) := by
  have e : deficit total Doubled.pivot.1=2*jumpRadius := by
    rw [deficit,jump_double.1,jump_double.2,jumpRadius,deficit,classicalTotal_eq,jumpTime]
    push_cast
    ring
  have a := reflected_factor second_arc
  rw [e,jump_double.1] at a
  exact a

end Return251
#print axioms Return251.first_arc
#print axioms Return251.second_arc
#print axioms Return251.first_digits
#print axioms Return251.second_digits
#print axioms Return251.pinned_ratio_iff
'''
out=root/'lean/DecimalData.lean'
if write:
    out.write_text(text)
else:
    assert out.read_text()==text
