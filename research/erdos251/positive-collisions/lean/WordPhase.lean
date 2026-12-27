import BinaryNeighbors

/-!
The local word ending at i+b uses exactly b consecutive primes.
Neither the preceding labels nor an approximation to the total is
part of its evaluation.
-/
noncomputable section
namespace Collision251
open Remote251 Info251

def word (i b : ℕ) : ℤ := horner (fun j => (p (i+j):ℤ)) b

theorem append_word (i b : ℕ) :
    word i (b+1)=2*word i b+p (i+b) := by rw [word,horner]; rfl

theorem word_pre (i b : ℕ) :
    (pre (i+b):ℤ)=2^b*pre i+word i b := by
  induction b with
  | zero => simp [word,horner]
  | succ b ih =>
    rw [← Nat.add_assoc,pre,append_word,pow_succ']
    push_cast
    rw [ih]
    ring

theorem word_tail (i b : ℕ) :
    (2:ℝ)^b*T i = word i b + T (i+b) := by
  have h : (pre (i+b):ℝ)=2^b*pre i+word i b := by exact_mod_cast word_pre i b
  rw [T,T,pow_add,h]
  ring

def link (i j : ℕ) (z : ℤ) : ℤ := z-pre i+pre j

theorem orbit_tail (i j : ℕ) (z : ℤ) :
    diff classicalTotal i j z = T i-T j-link i j z := by
  rw [diff,T,T,← classicalTotal_eq,link]
  push_cast
  ring

def raw (i j b : ℕ) (k : ℤ) := word i b-word j b-2^b*k

theorem word_diff (i j b : ℕ) (z : ℤ) :
    (2:ℝ)^b * diff classicalTotal i j z =
      raw i j b (link i j z) + (T (i+b)-T (j+b)) := by
  rw [orbit_tail,mul_sub,mul_sub,word_tail,word_tail,raw]
  push_cast
  ring

end Collision251
#print axioms Collision251.word_pre
#print axioms Collision251.word_tail
#print axioms Collision251.orbit_tail
#print axioms Collision251.word_diff
