import BitmapFold
import Remote

/-!
A contiguous bitmap with the genuine prime predicate advances
the ordinary zero-based prime index. This identifies the fold
with the numerator of the original series with no deletions.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251

def NextPrime (base i : ℕ) : Prop :=
  base ≤ p i ∧ ∀ b ≥ base, Nat.Prime b → p i ≤ b

variable {n base i x : ℕ}

theorem first_prime : NextPrime 0 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro b _ h
  rw [p,Nat.nth_prime_zero_eq_two]
  exact h.two_le

theorem NextPrime.pass (h : NextPrime base i) (r : ¬base.Prime) :
    NextPrime (base+1) i := by
  have e : base ≠ p i := fun u => r (u.symm ▸ (Nat.prime_nth_prime i : Nat.Prime (p i)))
  exact ⟨lt_of_le_of_ne h.1 e,fun b v => h.2 b (by omega)⟩

theorem NextPrime.take (h : NextPrime base i) (r : base.Prime) :
    p i=base ∧ NextPrime (base+1) (i+1) := by
  have e := (h.2 base le_rfl r).antisymm h.1
  refine ⟨e,?_,?_⟩
  · rw [← e]
    exact p_strictMono (Nat.lt_succ_self i)
  intro b v t
  by_contra! f
  have c : b ≤ p i := Nat.le_nth_of_lt_nth_succ f t
  omega

def AtCut (base i n : ℕ) (w : ℕ × ℕ) : Prop :=
  NextPrime (base+2^n) (i+w.1) ∧
  pre (i+w.1)+base=2^w.1*(pre i+base)+w.2

theorem single_bit (a : Marks base (2^0) x) (h : NextPrime base i) :
    AtCut base i 0 (foldBits 0 x) := by
  obtain ⟨b,c⟩ := a
  have f := c 0 (by decide)
  norm_num at b f
  rcases (show x=0 ∨ x=1 by omega) with y|y
  · subst x
    have r : ¬base.Prime := by simpa using f.symm
    simpa only [AtCut,foldBits,pow_zero,Nat.add_zero,one_mul,and_true] using h.pass r
  · subst x
    have r : base.Prime := by simpa using f
    obtain ⟨p',u⟩ := h.take r
    simp only [AtCut,foldBits,pow_zero,pow_one,Nat.add_zero,pre,p']
    exact ⟨u,by ring⟩

theorem AtCut.join {v w : ℕ × ℕ}
    (a : AtCut base i n v) (b : AtCut (base+2^n) (i+v.1) n w) :
    AtCut base i (n+1) (mergeWords (2^n) v w) := by
  obtain ⟨_,u⟩ := a
  obtain ⟨z,y⟩ := b
  simp only [AtCut,mergeWords,← add_assoc]
  constructor
  · rw [pow_succ, Nat.mul_two,← add_assoc]
    exact z
  rw [pow_add]
  have f : 2^w.1-1+1=2^w.1 := Nat.sub_add_cancel (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
  nlinarith only [y,congrArg (fun r : ℕ => 2^w.1*r) u,
    congrArg (fun r : ℕ => 2^n*r) f]

end Principal251
#print axioms Principal251.first_prime
#print axioms Principal251.NextPrime.pass
#print axioms Principal251.NextPrime.take
#print axioms Principal251.single_bit
#print axioms Principal251.AtCut.join
