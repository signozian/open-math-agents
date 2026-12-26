import SignedMasks

/-!
A reverse inequality in mean absolute value for an arbitrary
nonnegative weight. It needs no lower bound on atom probabilities.
-/
noncomputable section
namespace Report251
open Finset
variable {ι J : Type*} {T : ι → Type*} [Fintype J] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

theorem Scheme.reverse (s : Scheme ι J) (h f : Row T → ℝ) (D : Mask ι → ℝ)
    (nonneg : ∀ x, 0 ≤ h x) (exactF : s.apply f = f)
    (pos : ∀ A, 0 ≤ D A) (mixing : ∀ A x, |keep A (fun y => 1-h y) x| ≤ D A)
    (small : s.loss D ≤ 1/2) :
    avg (fun x => |f x|) ≤ 2*s.weight * avg (fun x => h x * |f x|) := by
  let g (x : Row T) : ℝ := if 0 ≤ f x then 1 else -1
  have hg (x : Row T) : |g x| ≤ 1 := by unfold g; split <;> simp
  have fg (x : Row T) : f x * g x = |f x| := by
    unfold g
    split
    · rw [mul_one,abs_of_nonneg (by assumption)]
    · rw [mul_neg_one,abs_of_neg (by linarith)]
  have eq : avg (fun x => f x * s.apply g x) = avg (fun x => |f x|) := by
    rw [s.adjoint,exactF]
    simp only [fg]
  have low := s.corrected (fun x => 1-h x) f g D pos mixing hg
  rw [exactF] at low
  have split : avg (fun x => (1-h x) * (f x * s.apply g x)) =
      avg (fun x => |f x|) - avg (fun x => h x * (f x * s.apply g x)) := by
    rw [← eq]
    simp only [avg,sub_mul,one_mul,sum_sub_distrib,mul_sub]
  rw [split] at low
  have upper : avg (fun x => h x * (f x * s.apply g x)) ≤
      s.weight * avg (fun x => h x * |f x|) := by
    calc
      _ ≤ avg (fun x => s.weight * (h x * |f x|)) := by
        apply avg_mono
        intro x
        rw [mul_left_comm s.weight,mul_comm s.weight]
        apply mul_le_mul_of_nonneg_left _ (nonneg x)
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (s.bounded g hg x) (abs_nonneg _)
      _ = _ := by rw [avg,avg,← mul_sum,mul_left_comm]
  have norm : 0 ≤ avg (fun x => |f x|) := (abs_nonneg (avg f)).trans (avg_abs f)
  linarith only [(le_abs_self _).trans low, upper, mul_le_mul_of_nonneg_right small norm]

end Report251
#print axioms Report251.Scheme.reverse
