import BandedVariance
import MaskCharacters

/-!
Conditional averages over independent finite deletion choices.
The mask is true for coordinates held fixed, and false in the fresh
part of the observation window.
-/
noncomputable section
namespace Thin251
open Finset Report251
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

def conditional (A : Mask ι) (f : Row T → ℂ) (x : Row T) :=
  expectC (fun y => f (mix A x y))

def centered (A : Mask ι) (f : Row T → ℂ) (x : Row T) :=
  f x - conditional A f x

theorem centered_bound (A : Mask ι) (f : Row T → ℂ)
    (unit : ∀ x, ‖f x‖ = 1) (x : Row T) :
    ‖centered A f x‖ ≤ 2 := by
  have h : ‖conditional A f x‖ ≤ 1 := norm_expectC (fun _ => unit _)
  refine (norm_sub_le _ _).trans ?_
  rw [unit]
  linarith

theorem centered_zero (A : Mask ι) (f g : Row T → ℂ)
    (fixed : ∀ x y, g (mix A x y) = g x) :
    (∑ x, centered A f x * g x) = 0 := by
  have h := Fintype.sum_equiv (swapOutside T A)
    (fun z => f (mix A z.1 z.2) * g z.1)
    (fun z => f z.1 * g z.1) (by
      intro z
      change _ = f (mix A z.1 z.2) * g (mix A z.1 z.2)
      rw [fixed])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have calcSum : (∑ x, conditional A f x * g x) = ∑ x, f x * g x := by
    simp only [conditional,expectC,mul_assoc,← mul_sum,sum_mul]
    rw [h]
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    exact expectC_const (Ω := Row T) (f x * g x)
  simp only [centered,sub_mul,sum_sub_distrib,calcSum,sub_self]

theorem centered_energy (S : Finset ℕ) (D : ℕ)
    (A : ℕ → Mask ι) (f : ℕ → Row T → ℂ)
    (unit : ∀ i ∈ S, ∀ x, ‖f i x‖ = 1)
    (past : ∀ i ∈ S, ∀ j ∈ S, i+D < j → ∀ x y,
      centered (A i) (f i) (mix (A j) x y) = centered (A i) (f i) x) :
    (∑ x, ‖∑ i ∈ S, centered (A i) (f i) x‖^2) ≤
      S.card * (2*D+1:ℝ) * Fintype.card (Row T) * 4 := by
  rw [← card_univ]
  apply banded_energy S univ (fun i => centered (A i) (f i)) D
  · exact fun i hi x _ => centered_bound _ _ (unit i hi) x
  · intro i hi j hj order
    rw [conjugate_gram]
    have hz := centered_zero (A j) (f j) (fun x => starRingEnd ℂ (centered (A i) (f i) x))
      (fun x y => congrArg (starRingEnd ℂ) (past i hi j hj order x y))
    unfold gram
    rw [hz,map_zero]

end Thin251
#print axioms Thin251.centered_bound
#print axioms Thin251.centered_zero
#print axioms Thin251.centered_energy
