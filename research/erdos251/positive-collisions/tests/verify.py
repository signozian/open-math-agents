"""Rebuild the finite counts and check the data behind both Lean occurrences."""
from certificate import verify,word
from dual import context,load
import subprocess,sys
from pathlib import Path

if not __debug__:raise RuntimeError('Enable assertions.')
root=Path(__file__).resolve().parent

for file,b,short in [('witness.json',105,False),('second.json',113,True)]:
    verify(file,b,short)

d,c,W=context()
assert d<1<<1118
text=(root.parent/'lean/ClosedBound.lean').read_text()
assert f'multiplier : ℕ :=\n  {d}\n' in text
assert f'upperInteger : ℕ :=\n  {c}\n' in text
print('Long multiple verified for the full 2304-prime word.',flush=True)
# Weaker formal rank bracket. The tests are uniform throughout it.
lo=16*10**15
hi=41125901746842624
seq=load('second')
for w in [216,220,224]:
    delta=(word(seq['left'][:w])-word(seq['right'][:w]))%(1<<w)
    assert (1<<w)<=2*lo*delta<=2*hi*delta<=9*(1<<w)
seq=load('witness')
D=(word(seq['left'][:104])-2*word(seq['right'][:103]))%(1<<104)
assert D==1277397916501421963==2*800000000000000119+920000000000000119-2*621301041749289197
assert all(str(p) in load('additional') for p in (920000000000000119,621301041749289197))
for mod in ('materialize.py','distribution.py'):
    subprocess.run([sys.executable,'-B',str(root/mod)],check=True)
print('All finite tests passed.')
