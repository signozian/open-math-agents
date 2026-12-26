import WindowCenter

/-!
Finite selection at one band. The tests need not be independent of
each other, and each may use its own set of observation times.
-/
noncomputable section
namespace Thin251
open Finset Report251
variable {Γ Ω : Type*}

theorem common_choice (S : Finset Γ) (J : Finset Ω) (f : Γ → Ω → ℂ)
    (D : Γ → ℝ) (ε : ℝ) (pos : 0 < ε)
    (h : ∀ i ∈ S, (∑ x ∈ J, ‖f i x‖^2) ≤ D i)
    (low : (∑ i ∈ S, D i) < J.card*ε^2) :
    ∃ x ∈ J, ∀ i ∈ S, ‖f i x‖ < ε := by
  by_contra! bad
  have each (x : Ω) (hx : x ∈ J) : ε^2 ≤ ∑ i ∈ S, ‖f i x‖^2 := by
    obtain ⟨i,hi,large⟩ := bad x hx
    exact (pow_le_pow_left₀ pos.le large 2).trans
      (single_le_sum (f := fun j => ‖f j x‖^2) (fun _ _ => sq_nonneg _) hi)
  have u := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,sum_comm] at u
  exact low.not_ge (u.trans (sum_le_sum h))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
    [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

theorem choose_centered (S : Finset Γ) (times : Γ → Finset ℕ)
    (width : Γ → ℕ) (A : Γ → ℕ → Mask ι) (f : Γ → ℕ → Row T → ℂ)
    (unit : ∀ γ ∈ S, ∀ i ∈ times γ, ∀ x, ‖f γ i x‖ = 1)
    (past : ∀ γ ∈ S, ∀ i ∈ times γ, ∀ j ∈ times γ, i+width γ < j → ∀ x y,
      centered (A γ i) (f γ i) (mix (A γ j) x y) = centered (A γ i) (f γ i) x)
    (ε : ℝ) (pos : 0 < ε)
    (small : (∑ γ ∈ S, (times γ).card * (2*width γ+1:ℝ)*4) < ε^2) :
    ∃ x : Row T, ∀ γ ∈ S, ‖∑ i ∈ times γ, centered (A γ i) (f γ i) x‖ < ε := by
  let D (γ : Γ) := (times γ).card * (2*width γ+1:ℝ)*Fintype.card (Row T)*4
  have low : (∑ γ ∈ S, D γ) < (univ : Finset (Row T)).card * ε^2 := by
    rw [card_univ]
    have e := mul_lt_mul_of_pos_left small
      (show (0:ℝ) < Fintype.card (Row T) by positivity)
    refine lt_of_eq_of_lt ?_ e
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by unfold D; ring
  obtain ⟨x,_,good⟩ := common_choice S univ
    (fun γ x => ∑ i ∈ times γ, centered (A γ i) (f γ i) x) D ε pos
    (fun γ hγ => centered_energy _ _ _ _ (unit γ hγ) (past γ hγ)) low
  exact ⟨x,good⟩

end Thin251
#print axioms Thin251.common_choice
#print axioms Thin251.choose_centered
