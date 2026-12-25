import RareProjection

/-!
A weighted count with a loss term has a positive proportion of successful
rows. Extra hits outside the chosen sites can be charged in probability.
The final Cauchy estimate uses only the marginal weight on translations.
-/
noncomputable section
namespace Density251
open Finset
variable {Ω : Type*} [Fintype Ω]

theorem success_mass (w y loss : Ω → ℝ) (x v : ℝ) (h : 0 < x)
    (hw : ∀ i, 0 ≤ w i) (hg : ∀ i, 0 ≤ loss i)
    (he : x ≤ ∑ i, w i * (y i - loss i))
    (hs : (∑ i, w i * (y i)^2) ≤ v) :
    x^2 ≤ (∑ i ∈ univ.filter (fun i => loss i < y i), w i) * v := by
  let good := univ.filter fun i => loss i < y i
  have small : x ≤ ∑ i ∈ good, w i * y i := by
    apply he.trans
    unfold good
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · exact mul_le_mul_of_nonneg_left (sub_le_self _ (hg i)) (hw i)
    · exact mul_nonpos_of_nonneg_of_nonpos (hw i) (sub_nonpos.mpr (le_of_not_gt (by assumption)))
  have sub : (∑ i ∈ good, w i * y i ^ 2) ≤ v :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (hw i) (sq_nonneg (y i)))).trans hs
  exact (pow_le_pow_left₀ h.le small 2).trans ((weighted_square good w y hw).trans
    (mul_le_mul_of_nonneg_left sub (sum_nonneg fun i _ => hw i)))

theorem remove_extra (w : Ω → ℝ) (a b : Ω → Prop) [DecidablePred a] [DecidablePred b]
    (hw : ∀ i, 0 ≤ w i) (u v : ℝ)
    (hu : u ≤ ∑ i ∈ univ.filter a, w i)
    (hv : (∑ i ∈ univ.filter b, w i) ≤ v) :
    u-v ≤ ∑ i ∈ univ.filter (fun i => a i ∧ ¬ b i), w i := by
  rw [sub_le_iff_le_add]
  refine hu.trans (le_trans ?_ (add_le_add_right hv _))
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases ha : a i <;> by_cases hb : b i <;> simp [ha,hb,hw i]

theorem unweight (s : Finset Ω) (w : Ω → ℝ) (B δ : ℝ) (hd : 0 ≤ δ)
    (many : δ * Fintype.card Ω ≤ ∑ i ∈ s, w i)
    (energy : (∑ i, w i^2) ≤ B * Fintype.card Ω) :
    δ^2 * Fintype.card Ω ≤ s.card * B := by
  by_cases empty : Fintype.card Ω = 0
  · have eq := card_le_univ s
    simp [empty,show s.card = 0 by omega]
  have pos : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Nat.pos_of_ne_zero empty
  apply le_of_mul_le_mul_right _ pos
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have sub : (∑ i ∈ s, w i^2) ≤ B * Fintype.card Ω :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sq_nonneg _)).trans energy
  calc
    _ = (δ * Fintype.card Ω)^2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) many 2).trans
      (cs.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left sub (by positivity)))

end Density251
#print axioms Density251.success_mass
#print axioms Density251.remove_extra
#print axioms Density251.unweight
