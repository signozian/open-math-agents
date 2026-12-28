import GapDeparture26

/-!
Eliminate the integer quantifier by evaluating the smaller of
the two nonnegative residues at each positive denominator.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

def dist (x m : ℕ) := min (x%m) (m-x%m)

theorem nearest (x : ℕ) {m : ℕ} (p : 0 < m) :
    (∀ a : ℤ, (dist x m:ℤ) ≤ |(x:ℤ)-a*m|) ∧
    ∃ a : ℤ, (dist x m:ℤ) = |(x:ℤ)-a*m| := by
  have h := Nat.mod_lt x p
  have u := Nat.mod_add_div x m
  have v : ((x%m:ℕ):ℤ)+(x/m:ℕ)*(m:ℤ)=x := by
    rw [mul_comm]
    exact_mod_cast u
  have r : (0:ℤ) ≤ m := by positivity
  constructor
  · intro a
    unfold dist
    rcases le_or_gt a ((x/m:ℕ):ℤ) with l|l
    · apply le_trans _ (le_abs_self _)
      have b := mul_le_mul_of_nonneg_right l r
      omega
    · apply le_trans _ (neg_le_abs _)
      have b := mul_le_mul_of_nonneg_right (show ((x/m:ℕ):ℤ)+1 ≤ a by omega) r
      rw [add_mul,one_mul] at b
      omega
  unfold dist
  rcases le_total (x%m) (m-x%m) with l|l
  · refine ⟨((x/m:ℕ):ℤ),?_⟩
    rw [min_eq_left l,abs_of_nonneg (by omega)]
    omega
  · refine ⟨((x/m:ℕ):ℤ)+1,?_⟩
    rw [min_eq_right l,add_mul,one_mul,abs_of_nonpos (by omega)]
    omega

open Remote251

def score (n k q : ℕ) := dist (q*word (n+1) k) (2^k)

def Grid (n M B R k : ℕ) := ∀ q ∈ Icc 1 M,
    22*R*2^k < 49*R*B*score n k q+2^k

instance gridDec (n M B R k : ℕ) : Decidable (Grid n M B R k) := by
  unfold Grid
  infer_instance

theorem grid_iff (n M B R k : ℕ) : Grid n M B R k ↔ Clear n M B R k := by
  have f (q : ℕ) := nearest (q*word (n+1) k) (show 0 < 2^k by positivity)
  constructor
  · intro v q a b z
    have t := v q (mem_Icc.mpr ⟨a,b⟩)
    have j := (f q).1 z
    push_cast at j
    apply lt_of_lt_of_le _ (add_le_add_left
      (mul_le_mul_of_nonneg_left j (show (0:ℤ) ≤ 49*R*B by positivity)) (2^k:ℤ))
    unfold score at t
    exact_mod_cast t
  · intro t q h
    obtain ⟨a,b⟩ := mem_Icc.mp h
    obtain ⟨z,y⟩ := (f q).2
    push_cast at y
    have c := t q a b z
    rw [← y] at c
    unfold score
    exact_mod_cast c

end Parity251
#print axioms Parity251.nearest
#print axioms Parity251.grid_iff
