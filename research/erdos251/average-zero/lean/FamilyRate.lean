import AimSpread

/-!
Uniform cost of a finite cover by conditional families, in units
that do not depend on a particular numerical denominator.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n k : ℕ} {F : Finset (Finset ℕ)}

theorem weights_ok (h : 32 ≤ n) (s : onList n F) {A : Finset ℕ} (a : A ∈ F) :
    0 ≤ weight (refSum n) A := (weight_pos (prefix_pos h le_rfl) (s A a)).le

theorem count_groups {X : Type*} (I : Finset X)
    (h : 32 ≤ n) (s : onList n F) (P : X → Finset ℕ → Prop) [∀ j, DecidablePred (P j)]
    (all : ∀ A ∈ F, ∃ i ∈ I, P i A) {R : ℝ}
    (rate : ∀ i ∈ I, (∑ A ∈ F with P i A, weight (refSum n) A) ≤ R) :
    (∑ A ∈ F, weight (refSum n) A) ≤ I.card * R := by
  apply (collect F I (weight (refSum n)) (fun _ a => weights_ok h s a) P all).trans
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum rate)

theorem ceiling_grid (h : 32 ≤ n) (b : Ceiling n k F) (u : Unison n F)
    (s : onList n F) :
    (∑ A ∈ F, mass (refSum n) A) ≤ (2:ℝ)^11 * 2^k := by
  apply (boost_total h (by positivity) (same_apart b u) (fits_image s)).trans
  linarith only [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=k)]

theorem exp_cost : (2:ℝ)^15500 ≤ Real.exp 10752 := by
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  norm_num
  linarith only [Real.log_two_lt_d9]

end Average251
#print axioms Average251.count_groups
#print axioms Average251.ceiling_grid
#print axioms Average251.exp_cost
