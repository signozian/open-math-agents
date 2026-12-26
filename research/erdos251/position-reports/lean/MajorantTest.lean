import JointTests
import SparseMajorant

/-!
The finite upper statistic belongs to the required class of observables.
Any supporting set where the full real part is too large must therefore
break at least one of the specified joint probabilities.
-/
noncomputable section
namespace Report251
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
    [∀ i, Fintype (T i)] {w : Row T → ℝ} {k : ℕ}

theorem sees_upper (ok : Exact T k w) (z : ℂ) (g : (i : ι) → T i → ℂ) :
    Agrees w (fun x => upper univ k z (fun i => g i (x i))) := by
  unfold upper startLayers layer
  simp only [mul_sum,Complex.re_sum]
  apply Agrees.add
  · apply Agrees.sum
    intro j hj
    apply Agrees.sum
    intro B hb
    have small := (mem_powersetCard.mp hb).2
    apply ok.observation B (by have := mem_range.mp hj; omega)
    intro x y same
    have e : ∏ i ∈ B, g i (x i) = ∏ i ∈ B, g i (y i) :=
      prod_congr rfl fun i hi => congrArg (g i) (same i hi)
    rw [e]
  · apply Agrees.sum
    intro B hb
    apply ok.observation B (mem_powersetCard.mp hb).2.le
    intro x y same
    apply prod_congr rfl
    intro i hi
    rw [same i hi]

variable [∀ i, Nonempty (T i)]
theorem excludes_support (z : ℂ) (g : (i : ι) → T i → ℂ) (hz : ‖z‖ = 1)
    (hg : ∀ i y, ‖1+g i y‖ = 1)
    (p : ∀ x, 0 ≤ w x) (hw : ∑ x, w x = 1)
    (L : ℝ) (lt : referenceCost g k < L)
    (force : ∀ x, 0 < w x → L ≤ (z * ∏ i, (1+g i (x i))).re) :
    ¬ Exact T k w := by
  intro ok
  have test := sees_upper ok z g
  apply lt.not_ge
  calc
    L = ∑ x, w x * L := by rw [← sum_mul,hw,one_mul]
    _ ≤ ∑ x, w x * upper univ k z (fun i => g i (x i)) := by
      apply sum_le_sum
      intro x _
      rcases (p x).eq_or_lt with h|h
      · rw [← h,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ h.le
      exact (force x h).trans (brackets _ _ _ _ hz (fun i => hg i (x i))).1
    _ = _ := test
    _ ≤ referenceCost g k := upper_mean g k z hz hg

end Report251
#print axioms Report251.sees_upper
#print axioms Report251.excludes_support
