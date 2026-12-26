import LatticeMass

/-!
Exponential tightness of the sum of height ratios. The bound holds
for every real shift of the grid and every positive denominator.
-/
noncomputable section
namespace Limit251
open Finset Remote251 Erase251 Zero251
open Classical

def expense (y : ℝ) (A : Finset ℕ) := ∑ i ∈ A, ratio y i

variable {n d : ℕ} {u y : ℝ} {A : Finset ℕ}

theorem exp_one {r : ℝ} (p : 0 ≤ r) (q : r ≤ 1) :
    Real.exp (r/5) ≤ 1+r/4 := by
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(r/5)))
    (by positivity : 0 ≤ 1+r/4)
  have h : 1 ≤ Real.exp (-(r/5))*(1+r/4) := by
    apply le_trans _ a
    nlinarith [mul_nonneg p (sub_nonneg.mpr q)]
  rw [Real.exp_neg,← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _),one_mul] at h
  exact h

theorem exp_total (h : 0 < base y n) (s : A ⊆ range n) :
    Real.exp (expense y A/5)*weight y A ≤ mass y A := by
  apply le_trans _ (full_gain h s)
  apply mul_le_mul_of_nonneg_right _ (weight_pos h s).le
  rw [expense,Finset.sum_div,Real.exp_sum]
  apply prod_le_prod
  · exact fun i _ => (Real.exp_pos _).le
  · intro i hi
    obtain ⟨p,q⟩ := ratio_bounds (base_pos h (show i+1 ≤ n from mem_range.mp (s hi)))
    exact exp_one p.le q.le

theorem cutoff (hd : 0 < d) (h : 1/4 ≤ base (refSum n) n)
    (u b : ℝ) (F : Finset (Finset ℕ)) (inside : F ⊆ lattice n d u)
    (cost : ∀ A ∈ F, b ≤ expense (refSum n) A) :
    Real.exp (b/5)*(∑ A ∈ F, weight (refSum n) A) ≤
      1 + 4*d*base (refSum n) 0 := by
  have high : 0 < base (refSum n) n := by linarith only [h]
  have sub : ∀ A ∈ lattice n d u, A ⊆ range n :=
    fun _ v => mem_powerset.mp (mem_filter.mp v).1
  have a := sum_le_sum_of_subset_of_nonneg (f:=mass (refSum n)) inside
    (fun _ v _ => (mass_pos high (sub _ v)).le)
  rw [mul_sum]
  apply le_trans _ (a.trans (lattice_bound hd h u))
  apply sum_le_sum
  intro A ha
  have s := sub A (inside ha)
  apply le_trans _ (exp_total high s)
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (cost A ha) (by norm_num)))
    (weight_pos high s).le

theorem lattice_weight (hd : 0 < d) (h : 1/4 ≤ base (refSum n) n) (u : ℝ) :
    ∑ A ∈ lattice n d u, weight (refSum n) A ≤ 1 + 4*d*base (refSum n) 0 := by
  have high : 0 < base (refSum n) n := by linarith only [h]
  have b : ∀ A ∈ lattice n d u, 0 ≤ expense (refSum n) A := by
    intro A ha
    have s := mem_powerset.mp (mem_filter.mp ha).1
    exact sum_nonneg fun i hi =>
      (ratio_bounds (base_pos high (show i+1 ≤ n from mem_range.mp (s hi)))).1.le
  simpa only [zero_div,Real.exp_zero,one_mul] using
    cutoff hd h u 0 _ (Subset.refl _) b

end Limit251
#print axioms Limit251.exp_total
#print axioms Limit251.cutoff
#print axioms Limit251.lattice_weight
