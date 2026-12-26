import Mathlib.Tactic

/-!
Two forms of the same finite Gram identity. One averages over possible
deletions and one sums centered errors over observation times.
-/
noncomputable section
namespace Thin251
open Finset
variable {ι κ : Type*}

def gram (J : Finset κ) (z : ι → κ → ℂ) (i j : ι) :=
  ∑ x ∈ J, z i x * starRingEnd ℂ (z j x)

theorem energy (S : Finset ι) (J : Finset κ) (z : ι → κ → ℂ) :
    (∑ x ∈ J, ‖∑ i ∈ S, z i x‖^2) =
      ∑ i ∈ S, ∑ j ∈ S, (gram J z i j).re := by
  have one (x : κ) : ‖∑ i ∈ S, z i x‖^2 =
      ∑ i ∈ S, ∑ j ∈ S, (z i x * starRingEnd ℂ (z j x)).re := by
    rw [← Complex.normSq_eq_norm_sq]
    have h (a : ℂ) : Complex.normSq a = (a * starRingEnd ℂ a).re := by
      rw [Complex.mul_conj,Complex.ofReal_re]
    rw [h,map_sum,sum_mul]
    simp only [mul_sum,Complex.re_sum]
  simp_rw [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [gram,Complex.re_sum]

theorem gram_le (J : Finset κ) (z : ι → κ → ℂ) {B : ℝ} (hb : 0 ≤ B)
    {i j : ι} (u : ∀ x ∈ J, ‖z i x‖ ≤ B) (v : ∀ x ∈ J, ‖z j x‖ ≤ B) :
    ‖gram J z i j‖ ≤ J.card * B^2 := by
  have t (x : κ) (hx : x ∈ J) : ‖z i x * starRingEnd ℂ (z j x)‖ ≤ B^2 := by
    rw [norm_mul,Complex.norm_conj,sq]
    exact mul_le_mul (u x hx) (v x hx) (norm_nonneg _) hb
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum t

theorem total_energy (S : Finset ι) (J : Finset κ) (z : ι → κ → ℂ)
    (D : ℝ) (hd : 0 ≤ D) (unit : ∀ i ∈ S, ∀ x ∈ J, ‖z i x‖ ≤ 1)
    (small : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖gram J z i j‖ ≤ D) :
    (∑ x ∈ J, ‖∑ i ∈ S, z i x‖^2) ≤ S.card * ((J.card:ℝ)+S.card*D) := by
  classical
  rw [energy]
  have bound (i : ι) (hi : i ∈ S) : (∑ j ∈ S, (gram J z i j).re) ≤ J.card + S.card*D := by
    calc
      _ ≤ ∑ j ∈ S, ((if j=i then (J.card:ℝ) else 0) + D) := by
        apply sum_le_sum
        intro j hj
        apply (Complex.re_le_norm _).trans
        by_cases e : j=i
        · subst j
          have h := gram_le J z zero_le_one (unit i hi) (unit i hi)
          simpa using h.trans (le_add_of_nonneg_right hd)
        · simpa [e] using small i hi j hj (Ne.symm e)
      _ = _ := by rw [sum_add_distrib]; simp [hi]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bound

end Thin251
#print axioms Thin251.energy
#print axioms Thin251.gram_le
#print axioms Thin251.total_energy
