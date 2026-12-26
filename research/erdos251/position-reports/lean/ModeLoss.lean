import MaskBernoulli

/-!
Pass from a finite expansion of the density error to a deterministic
sum of attenuated coefficients.
-/
noncomputable section
namespace Report251
open Finset
variable {ι Γ : Type*} [Fintype ι] [Fintype Γ]

def expense (c : Γ → ℂ) (d : Γ → ι → ℝ) (A : Mask ι) :=
  ∑ u, ‖c u‖ * overlap (d u) A

def penalty (c : Γ → ℂ) (d : Γ → ι → ℝ) :=
  ∑ u, ‖c u‖ * Real.exp (-(∑ i, (1 - d u i))/4)

theorem expense_pos (c : Γ → ℂ) (d : Γ → ι → ℝ) (hd : ∀ u i, 0 ≤ d u i) (A : Mask ι) :
    0 ≤ expense c d A := by
  apply sum_nonneg
  intro u _
  apply mul_nonneg (norm_nonneg _)
  apply prod_nonneg
  intro i _
  split
  · exact zero_le_one
  · exact hd u i

variable [DecidableEq ι]

theorem expense_bound (c : Γ → ℂ) (d : Γ → ι → ℝ)
    (hd : ∀ u i, d u i ∈ Set.Icc (0:ℝ) 1)
    (p r : ℝ) (hp : p ∈ Set.Icc (0:ℝ) (1/2)) (hr : r ∈ Set.Icc (0:ℝ) (1/2)) :
    (∑ A : Mask ι, ∑ B : Mask ι, prob p A * prob r B * expense c d (both A B)) ≤
      penalty c d := by
  let F (A B : Mask ι) (u : Γ) := prob p A * prob r B *
    (‖c u‖ * overlap (d u) (both A B))
  have swap (A : Mask ι) : (∑ B, ∑ u, F A B u) = ∑ u, ∑ B, F A B u := sum_comm
  simp only [expense,mul_sum]
  change (∑ A, ∑ B, ∑ u, F A B u) ≤ _
  simp_rw [swap]
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  refine le_trans (b := ‖c u‖ * ∑ A : Mask ι, ∑ B : Mask ι,
    prob p A * prob r B * overlap (d u) (both A B)) ?_
    (mul_le_mul_of_nonneg_left (overlap_decay p r _ hp hr (hd u)) (norm_nonneg _))
  simp only [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro A _
  exact sum_congr rfl (fun B _ => by unfold F; ring)

variable {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

def moduli (ξ : Γ → (i : ι) → T i → ℂ) (u : Γ) (i : ι) := ‖expectC (ξ u i)‖

theorem mode_bound (c : Γ → ℂ) (ξ : Γ → (i : ι) → T i → ℂ)
    (hu : ∀ u i y, ‖ξ u i y‖ = 1)
    (h : Row T → ℝ) (modes : ∀ x, 1 - h x = ∑ u, (c u * ∏ i, ξ u i (x i)).re)
    (A : Mask ι) (x : Row T) :
    |keep A (fun y => 1-h y) x| ≤ expense c (moduli ξ) A := by
  have eq : keep A (fun y => 1-h y) x =
      ∑ u, keep A (fun z : Row T => (c u * ∏ i, ξ u i (z i)).re) x := by
    simp only [keep,avg,modes]
    rw [sum_comm,mul_sum]
  rw [eq]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun u _ => single_mode (ξ u) (hu u) _ _ _)

end Report251
#print axioms Report251.expense_bound
#print axioms Report251.mode_bound
