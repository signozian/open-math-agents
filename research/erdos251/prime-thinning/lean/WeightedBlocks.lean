import FiniteGram
import AlignedScore

/-!
Almost orthogonality controls the average absolute correlation with
any single weight vector. The argument aligns every row separately.
-/
noncomputable section
namespace Thin251
open Finset Bridge251
variable {ι κ : Type*}

theorem align_gram (J : Finset κ) (z : ι → κ → ℂ) (a : ι → ℂ) (i j : ι) :
    gram J (fun k x => a k * z k x) i j =
      a i * starRingEnd ℂ (a j) * gram J z i j := by
  simp only [gram,map_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem weighted_blocks (S : Finset ι) (J : Finset κ) (z : ι → κ → ℂ)
    (w : κ → ℂ) (hw : ∀ x ∈ J, ‖w x‖ ≤ 1)
    (D : ℝ) (hd : 0 ≤ D) (unit : ∀ i ∈ S, ∀ x ∈ J, ‖z i x‖ ≤ 1)
    (small : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖gram J z i j‖ ≤ D) :
    (∑ i ∈ S, ‖∑ x ∈ J, w x * z i x‖)^2 ≤
      J.card * (S.card * ((J.card:ℝ)+S.card*D)) := by
  let a (i : ι) := align (∑ x ∈ J, w x * z i x)
  let f (i : ι) (x : κ) := a i * z i x
  have size (i : ι) : ‖a i‖ ≤ 1 := (aligned _).1
  have hf (i : ι) (hi : i ∈ S) (x : κ) (hx : x ∈ J) : ‖f i x‖ ≤ 1 := by
    unfold f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (size i)).trans (unit _ hi _ hx)
  have off (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (ne : i ≠ j) :
      ‖gram J f i j‖ ≤ D := by
    unfold f
    rw [align_gram,norm_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_right (norm_nonneg _) (size j)).trans (size i))).trans
      (small _ hi _ hj ne)
  have each (i : ι) : ‖∑ x ∈ J, w x * z i x‖ = ∑ x ∈ J, (w x * f i x).re := by
    rw [← (aligned _).2,← Complex.re_sum]
    change (a i * _).re = _
    rw [mul_sum]
    exact congrArg Complex.re (sum_congr rfl (fun _ _ => by unfold f; ring))
  have sum : (∑ i ∈ S, ‖∑ x ∈ J, w x * z i x‖) ≤ ∑ x ∈ J, ‖∑ i ∈ S, f i x‖ := by
    simp_rw [each]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    rw [← Complex.re_sum,← mul_sum]
    exact (Complex.re_le_norm _).trans (by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw x hx))
  have cs := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun x => ‖∑ i ∈ S, f i x‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  refine (pow_le_pow_left₀ (by positivity) sum 2).trans (cs.trans ?_)
  exact mul_le_mul_of_nonneg_left (total_energy S J f D hd hf off) (Nat.cast_nonneg _)

end Thin251
#print axioms Thin251.align_gram
#print axioms Thin251.weighted_blocks
