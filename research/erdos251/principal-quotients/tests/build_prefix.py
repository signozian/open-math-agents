"""Connect the generated arithmetic with the natural prefix recursion."""
from pathlib import Path
import sys
from build_word import generate

if not __debug__:
    raise SystemExit('Keep assertions enabled')

_,word=generate(20,16)
source=f'''import ReadPrime
import WordData

/-!
The exact numerator for the first 82,025 terms of the unedited series.
-/
namespace Principal251
open Remote251

def literal : ℕ := {hex(word)}

theorem real_prefix : pre 82025 = literal := by
  exact read_prime (N:=1048576) (n:=20) (s:=1023) (by decide) (by decide) word_result

end Principal251
#print axioms Principal251.real_prefix
'''
f=Path(__file__).resolve().parents[1]/'lean/TruePrefix.lean'
if sys.argv[1:]==['--write']:
    f.write_text(source)
else:
    assert f.read_text()==source
