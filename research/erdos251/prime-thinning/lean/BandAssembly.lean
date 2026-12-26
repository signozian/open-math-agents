import CommonChoice
import StretchCount

/-!
Use a single selection for a finite list of observations. A test may be
computed from a truncated prefix. Uniform estimates on its conditional
means are supplied separately from the variance bound.
-/
noncomputable section
namespace Thin251
open Finset Report251
variable {ι Γ : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
    [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

theorem assemble (S : Finset Γ) (times : Γ → Finset ℕ)
    (width : Γ → ℕ) (A : Γ → ℕ → Mask ι) (f : Γ → ℕ → Row T → ℂ)
    (unit : ∀ γ ∈ S, ∀ i ∈ times γ, ∀ x, ‖f γ i x‖ = 1)
    (past : ∀ γ ∈ S, ∀ i ∈ times γ, ∀ j ∈ times γ, i+width γ < j → ∀ x y,
      centered (A γ i) (f γ i) (mix (A γ j) x y) = centered (A γ i) (f γ i) x)
    (ε : ℝ) (pos : 0 < ε)
    (small : (∑ γ ∈ S, (times γ).card * (2*width γ+1:ℝ)*4) < ε^2) :
    ∃ x : Row T, ∀ γ ∈ S, ∀ (g : ℕ → ℂ) (D R : ℝ),
      (∑ i ∈ times γ, ‖conditional (A γ i) (f γ i) x‖) ≤ D →
      (∑ i ∈ times γ, ‖g i - f γ i x‖) ≤ R →
      ‖∑ i ∈ times γ, g i‖ < R + (ε + D) := by
  obtain ⟨x,ok⟩ := choose_centered S times width A f unit past ε pos small
  refine ⟨x,?_⟩
  intro γ hγ g D R avg tail
  have eq : (∑ i ∈ times γ, g i) = (∑ i ∈ times γ, (g i - f γ i x)) +
      ((∑ i ∈ times γ, centered (A γ i) (f γ i) x) +
       (∑ i ∈ times γ, conditional (A γ i) (f γ i) x)) := by
    simp only [centered,sum_sub_distrib]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt ?_ ?_)
  · exact (norm_sum_le _ _).trans tail
  · exact (norm_add_le _ _).trans_lt
      (add_lt_add_of_lt_of_le (ok γ hγ) ((norm_sum_le _ _).trans avg))

theorem approximate_choice {α : Type*} (F G : α → ℝ) (t : ℝ) (x : α)
    (approx : ∀ a, |F a-G a| ≤ t/8) (chosen : G x ≤ 3*t/4) (ht : 0 < t) :
    F x < t := by linarith [(abs_le.mp (approx x)).2]

theorem detectable {α : Type*} (F G : α → ℝ) (t : ℝ)
    (approx : ∀ a, |F a-G a| ≤ t/8) (good : ∃ a, F a < t/2) (ht : 0 < t) :
    ∃ a, G a < 3*t/4 := by
  obtain ⟨x,hx⟩ := good
  exact ⟨x,by linarith [(abs_le.mp (approx x)).1]⟩

end Thin251
#print axioms Thin251.assemble
#print axioms Thin251.approximate_choice
#print axioms Thin251.detectable
