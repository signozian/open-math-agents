import Mathlib.Tactic

/-!
At each step the child averages are a martingale. Minimizing an
approximation to the sum of squared moduli costs twice its error.
-/
noncomputable section
namespace Thin251
open Finset
variable {ι α : Type*}

def potential (J : Finset ι) (f : ι → ℂ) : ℝ := ∑ i ∈ J, ‖f i‖^2

theorem increment_identity (A : Finset α) (f : ℂ) (g : α → ℂ)
    (mean : ∑ a ∈ A, (g a-f) = 0) :
    ∑ a ∈ A, ‖g a‖^2 = ∑ a ∈ A, (‖f‖^2 + ‖g a-f‖^2) := by
  have each (a : α) : ‖g a‖^2 =
      (‖f‖^2 + ‖g a-f‖^2) + 2*((g a-f)*starRingEnd ℂ f).re := by
    have h := Complex.normSq_add (g a-f) f
    rw [sub_add_cancel,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq] at h
    linarith only [h]
  simp_rw [each]
  rw [sum_add_distrib,← mul_sum,← Complex.re_sum,← sum_mul,mean]
  simp

theorem average_price (A : Finset α) (J : Finset ι) (f : ι → ℂ) (g : α → ι → ℂ)
    (B : ι → ℝ) (mean : ∀ i ∈ J, ∑ a ∈ A, (g a i-f i) = 0)
    (cost : ∀ a ∈ A, ∀ i ∈ J, ‖g a i-f i‖ ≤ B i) :
    ∑ a ∈ A, potential J (g a) ≤ ∑ _a ∈ A, (potential J f + ∑ i ∈ J, (B i)^2) := by
  unfold potential
  simp_rw [← sum_add_distrib]
  rw [sum_comm,sum_comm (s := A)]
  apply sum_le_sum
  intro i hi
  rw [increment_identity A (f i) (fun a => g a i) (mean i hi)]
  exact sum_le_sum fun a ha => add_le_add_right
    (pow_le_pow_left₀ (norm_nonneg _) (cost a ha i hi) _) _

theorem greedy_step (A : Finset α) (J : Finset ι) (f : ι → ℂ) (g : α → ι → ℂ)
    (B : ι → ℝ) (mean : ∀ i ∈ J, ∑ a ∈ A, (g a i-f i) = 0)
    (cost : ∀ a ∈ A, ∀ i ∈ J, ‖g a i-f i‖ ≤ B i)
    (approx : α → ℝ) (ε : ℝ)
    (err : ∀ a ∈ A, |approx a-potential J (g a)| ≤ ε)
    {x : α} (inA : x ∈ A) (chosen : ∀ a ∈ A, approx x ≤ approx a) :
    potential J (g x) ≤ potential J f + (∑ i ∈ J, (B i)^2) + 2*ε := by
  obtain ⟨y,hy,h⟩ := exists_le_of_sum_le (show A.Nonempty from ⟨x,inA⟩)
    (average_price A J f g B mean cost)
  linarith only [h,chosen y hy,(abs_le.mp (err x inA)).1,(abs_le.mp (err y hy)).2]

theorem accumulate (P : ℕ → ℝ) (M : ℕ) (D : ℝ) (start : P 0 = 0)
    (step : ∀ i < M, P (i+1) ≤ P i + D) : P M ≤ M*D := by
  have h := sum_le_sum (s := range M) (fun i hi =>
    show P (i+1)-P i ≤ D by linarith only [step i (mem_range.mp hi)])
  simpa only [sum_range_sub,start,sub_zero,sum_const,card_range,nsmul_eq_mul] using h

end Thin251
#print axioms Thin251.increment_identity
#print axioms Thin251.greedy_step
#print axioms Thin251.accumulate
