import GridBudget

/-!
Pay the original weights before a chosen cut and use the stronger
potential for what follows the cut. The cut can be chosen separately
on each branch.
-/
noncomputable section
namespace Limit251
open Finset Remote251 Erase251 Zero251

variable {n m : ℕ} {y : ℝ} {A E : Finset ℕ}

theorem branch (h : 0 < base y n) (hm : m ≤ n) (he : E ⊆ range m) (t : ℝ) :
    (∑ A ∈ (range n).powerset with A ∩ range m = E,
      mass y A * share y t A n) ≤ mass y E * share y t E m := by
  induction n,hm using Nat.le_induction with
  | base =>
    have s : ((range m).powerset.filter fun A => A ∩ range m = E) = {E} := by
      ext A
      rw [mem_filter,mem_powerset,mem_singleton]
      exact ⟨fun e => (inter_eq_left.mpr e.1).symm.trans e.2,
        fun e => by subst A; exact ⟨he,inter_eq_left.mpr he⟩⟩
    rw [s,sum_singleton]
  | succ i hi ih =>
    apply le_trans _ (ih (base_pos h (Nat.le_succ i)))
    rw [sum_filter,sum_filter,range_add_one,sum_powerset_insert notMem_range_self,← sum_add_distrib]
    apply sum_le_sum
    intro A ha
    rw [insert_inter_of_notMem (show i ∉ range m from fun e => (mem_range.mp e).not_ge hi)]
    by_cases eq : A ∩ range m = E
    · simp only [if_pos eq]
      exact vertex h (mem_powerset.mp ha) t
    · simp [eq]

theorem weight_le (h : 0 < base y n) (s : A ⊆ range n) :
    weight y A ≤ mass y A := by
  apply le_trans _ (exp_total h s)
  have z : 0 ≤ expense y A := sum_nonneg fun j hj =>
    (ratio_bounds (base_pos h (show j+1 ≤ n from mem_range.mp (s hj)))).1.le
  exact le_mul_of_one_le_left (weight_pos h s).le
    (Real.one_le_exp_iff.mpr (by positivity))

theorem earlier_cost (h : 0 < base y n) (s : A ⊆ range n) (e : E ⊆ A) :
    mass y E * weight y A ≤ weight y E * mass y A := by
  have a : mass y A = mass y (A \ E) * mass y E := (prod_sdiff e).symm
  have b : weight y A = weight y (A \ E) * weight y E := (prod_sdiff e).symm
  have k : A \ E ⊆ range n := (sdiff_subset : A \ E ⊆ A).trans s
  have l := e.trans s
  have w := mul_le_mul_of_nonneg_right (weight_le h k)
    (mul_pos (mass_pos h l) (weight_pos h l)).le
  rw [a,b]
  linarith only [w]

theorem old_branch (h : 0 < base y n) (hm : m ≤ n) (he : E ⊆ range m) (t : ℝ) :
    (∑ A ∈ (range n).powerset with A ∩ range m = E,
      weight y A * share y t A n) ≤ weight y E * share y t E m := by
  apply le_of_mul_le_mul_left _ (mass_pos (base_pos h hm) he)
  have z := mul_le_mul_of_nonneg_left (branch h hm he t) (weight_pos (base_pos h hm) he).le
  rw [mul_left_comm (weight y E) (mass y E) (share y t E m)] at z
  apply le_trans _ z
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro A ha
  obtain ⟨u,a⟩ := mem_filter.mp ha
  have sub : E ⊆ A := a ▸ inter_subset_left
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (earlier_cost h (mem_powerset.mp u) sub)
    (psi_pos _)

end Limit251
#print axioms Limit251.branch
#print axioms Limit251.earlier_cost
#print axioms Limit251.old_branch
