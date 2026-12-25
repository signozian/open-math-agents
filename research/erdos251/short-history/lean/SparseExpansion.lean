import CirclePhase

/-!
Pointwise bound for discarding high-order terms of a product of
near-constant factors. The scale parameter is free.
-/
noncomputable section
namespace Phase251
open Finset
variable {ι : Type*}

def partialProduct (S : Finset ι) (r : ℕ) (f : ι → ℂ) :=
  ∑ B ∈ S.powerset.filter (fun B => B.card ≤ r), ∏ i ∈ B, f i

theorem sparse_error (S : Finset ι) (r : ℕ) (f : ι → ℂ) (t : ℝ) (ht : 1 ≤ t) :
    t^(r+1)*‖(∏ i ∈ S, (1+f i)) - partialProduct S r f‖ ≤
      ∏ i ∈ S, (1+t*‖f i‖) := by
  have tn : 0 ≤ t := zero_le_one.trans ht
  let bad := S.powerset.filter (fun B => ¬ B.card ≤ r)
  have split : (∏ i ∈ S, (1+f i)) - partialProduct S r f =
      ∑ B ∈ bad, ∏ i ∈ B, f i := by
    rw [prod_one_add]
    rw [← sum_filter_add_sum_filter_not S.powerset (fun B => B.card ≤ r),partialProduct]
    unfold bad
    abel
  rw [split,prod_one_add]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg tn _)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := bad)
    (filter_subset _ _) (fun _ _ _ => prod_nonneg fun i _ => mul_nonneg tn (norm_nonneg _)))
  apply sum_le_sum
  intro B h
  rw [norm_prod,prod_mul_distrib,prod_const]
  have hi := (mem_filter.mp h).2
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by omega)) (by positivity)

theorem partial_mass (S : Finset ι) (r : ℕ) (f : ι → ℂ) :
    (∑ B ∈ S.powerset.filter (fun B => B.card ≤ r), ∏ i ∈ B, ‖f i‖) ≤
      ∏ i ∈ S, (1+‖f i‖) := by
  rw [prod_one_add]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => prod_nonneg fun _ _ => norm_nonneg _)

end Phase251
#print axioms Phase251.sparse_error
#print axioms Phase251.partial_mass
