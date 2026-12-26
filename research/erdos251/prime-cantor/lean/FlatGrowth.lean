import FlatCarry

/-!
The actual tail cannot have nonpositive carry in a long stretch
of equal ratios. The sum of these carries has a telescoping bound.
-/
noncomputable section
namespace Exit251
open Remote251 Finset
variable {q : ℕ → ℕ} {B n k : ℕ}

theorem upper_growth (hq : Valid q) (flat : Flat q B n k) :
    carry q B (n+k) ≤ (B:ℝ)^k * carry q B n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have m := mul_le_mul_of_nonneg_left (ih (flat.initial k (by omega)))
      (Nat.cast_nonneg (α := ℝ) B)
    rw [← Nat.add_assoc,carry_step hq (flat k (by omega)),pow_succ',mul_assoc]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans m

theorem positive (hq : Valid q) (hb : 2 ≤ B) (flat : Flat q B n (k+1))
    (room : (p (n+(k+1)):ℝ) < (B:ℝ)^k) : 0 < carry q B n := by
  by_contra! bad
  have one : carry q B (n+1) ≤ -1 := by
    have eq : q n = B := by simpa using flat 0 (by omega)
    rw [carry_step hq eq]
    have h : (1:ℝ) ≤ g n := by exact_mod_cast g_pos n
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) B) bad]
  have up := (upper_growth hq (flat.cut 1 k (by omega))).trans
    (mul_le_mul_of_nonneg_left one (by positivity))
  rw [show n+1+k=n+(k+1) by omega] at up
  linarith only [up,(carry_bound hq hb (n+(k+1))).1,room]

theorem account (hq : Valid q) (flat : Flat q B n k) :
    ((B:ℝ)-1) * (∑ j ∈ range k, carry q B (n+j)) =
    (p (n+k):ℝ) - p n + carry q B (n+k) - carry q B n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,mul_add,ih (flat.initial k (by omega)),
      ← Nat.add_assoc,carry_step hq (flat k (by omega)),gap_real]
    ring

end Exit251
#print axioms Exit251.upper_growth
#print axioms Exit251.positive
#print axioms Exit251.account
