import FlatGrowth

/-!
Using a few additional gaps removes the terminal state from the main
part of the counting budget. No individual gap bound is assumed.
-/
noncomputable section
namespace Exit251
open Remote251 Finset
variable {q : ℕ → ℕ} {B n k : ℕ}

theorem amplify (hq : Valid q) (hb : 2 ≤ B) (flat : Flat q B n k) :
    (B:ℝ)^k * (carry q B n - ((p (n+k):ℝ)-p n)) ≤ carry q B (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have base : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    have pow : (1:ℝ) ≤ (B:ℝ)^(k+1) := one_le_pow₀ base
    have up := mul_le_mul_of_nonneg_left (ih (flat.initial k (by omega)))
      (Nat.cast_nonneg (α := ℝ) B)
    have cg := mul_le_mul_of_nonneg_right pow (Nat.cast_nonneg (α := ℝ) (g (n+k)))
    rw [← Nat.add_assoc,carry_step hq (flat k (by omega))]
    rw [gap_real] at cg ⊢
    rw [pow_succ'] at cg ⊢
    linarith only [cg,up]

theorem short_budget (hq : Valid q) (hb : 2 ≤ B) (r : ℕ) (flat : Flat q B n (k+r))
    (hp : 0 ≤ carry q B n) :
    ((B:ℝ)-1) * (∑ j ∈ range k, carry q B (n+j)) ≤
      (p (n+(k+r)):ℝ) - p n + carry q B (n+(k+r))/(B:ℝ)^r := by
  have hb0 : 0 < B := by omega
  have e := amplify hq hb (flat.cut k r le_rfl)
  rw [Nat.add_assoc n k r,mul_comm] at e
  have h := (le_div_iff₀ (by positivity : 0 < (B:ℝ)^r)).mpr e
  rw [account hq (flat.initial k (by omega))]
  linarith only [hp,h]

end Exit251
#print axioms Exit251.amplify
#print axioms Exit251.short_budget
