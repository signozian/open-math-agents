import CoreClasses

/-!
A certificate comprises only integers. It excludes rational points
of every denominator in a specified range from an entire interval.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def guardWord (W V H L : ℕ) : Prop :=
  ∃ c u : ℕ, 0 < c ∧ c*H < Nat.dist (c*W) (V*u) ∧
    L*(Nat.dist (c*W) (V*u)+c*H) < V

theorem real_dist (a b : ℕ) : (Nat.dist a b:ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (a:ℝ) ≤ b))]
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (b:ℝ) ≤ a))]

theorem guard_excludes {W V H L b : ℕ} {x : ℝ}
    (p : 0 < b) (c : clears b x) (g : guardWord W V H L)
    (cl : |(V:ℝ)*x-W| ≤ H) : L < b := by
  by_contra! small
  obtain ⟨a,u,pa,h,k⟩ := g
  have vp : 0 < V := lt_of_le_of_lt (Nat.zero_le _) k
  have z : (a:ℝ)*H < (Nat.dist (a*W) (V*u):ℝ) := by exact_mod_cast h
  have w : (b:ℝ)*(↑(Nat.dist (a*W) (V*u))+(a:ℝ)*H) < V := by
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_right _ small) k
  rw [real_dist] at z w
  push_cast at z w
  have y := mul_le_mul_of_nonneg_left cl (Nat.cast_nonneg (α:=ℝ) a)
  have ne : (a:ℝ)*x-u ≠ 0 := by
    intro e
    have s : (a:ℝ)*W-V*u = -((a:ℝ)*(V*x-W)) := by
      linarith only [congrArg (fun t : ℝ => (V:ℝ)*t) e]
    rw [s,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at z
    exact z.not_ge y
  have f : (b:ℝ)*|(a:ℝ)*x-u|<1 := by
    have t := abs_sub_le ((a:ℝ)*(V*x)) ((a:ℝ)*W) ((V:ℝ)*u)
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) a)] at t
    have r : |(a:ℝ)*(V*x)-V*u| = (V:ℝ)*|(a:ℝ)*x-u| := by
      rw [mul_left_comm,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    rw [r] at t
    have s := mul_le_mul_of_nonneg_left (t.trans (add_le_add_left y _))
      (Nat.cast_nonneg (α:=ℝ) b)
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ V by positivity)
    linarith only [s,w]
  apply ne
  apply sub_eq_zero.mpr
  apply cleared_equal (b:=b) _ _ p f
  · obtain ⟨z,e⟩ := c
    exact ⟨a*z,by push_cast;rw [mul_left_comm,e]⟩
  · exact ⟨(b:ℤ)*u,by push_cast; rfl⟩

end Average251
#print axioms Average251.real_dist
#print axioms Average251.guard_excludes
