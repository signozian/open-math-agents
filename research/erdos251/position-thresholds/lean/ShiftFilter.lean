import Mathlib.Tactic

/-!
A finite Fourier filter using translations. A prescribed eigenvalue
is retained, all other nodes of the list vanish, and an explicit
product bounds the cost at every other frequency.
-/
noncomputable section
namespace Bridge251
open Finset
variable {ι Ω : Type*}

def select (τ : Ω → Ω) (a : ι → ℂ) (i : ι) (g : Ω → ℂ) :
    List ι → Ω → ℂ
  | [],x => g x
  | j::L,x => (select τ a i g L (τ x) - a j * select τ a i g L x) / (a i - a j)

def scalar (a : ι → ℂ) (i u : ι) : List ι → ℂ
  | [] => 1
  | j::L => ((a u - a j) / (a i - a j)) * scalar a i u L

theorem own (a : ι → ℂ) (i : ι) (L : List ι) (apart : ∀ j ∈ L, a i ≠ a j) :
    scalar a i i L = 1 := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [scalar,div_self (sub_ne_zero.mpr (apart j (by simp))),
      ih (fun l hl => apart l (by simp [hl])),one_mul]

theorem annihilate (a : ι → ℂ) (i u : ι) (L : List ι) (h : u ∈ L) :
    scalar a i u L = 0 := by
  induction L with
  | nil => simp at h
  | cons j L ih =>
    rcases List.mem_cons.mp h with eq|inside
    · subst j
      simp [scalar]
    · rw [scalar,ih inside,mul_zero]

theorem step_filter (τ : Ω → Ω) (a : ι → ℂ) (i : ι) (g : Ω → ℂ)
    (S : Finset ι) (U : ι → Ω → ℂ) (b : ι → ℂ)
    (eigen : ∀ u ∈ S, ∀ x, U u (τ x) = a u * U u x)
    (fourier : ∀ x, g x = ∑ u ∈ S, b u * U u x) (L : List ι) (x : Ω) :
    select τ a i g L x = ∑ u ∈ S, (scalar a i u L * b u) * U u x := by
  induction L generalizing x with
  | nil => simp only [select,scalar,one_mul,fourier]
  | cons j L ih =>
    rw [select,ih,ih,mul_sum,← sum_sub_distrib,sum_div]
    apply sum_congr rfl
    intro u hu
    rw [eigen u hu,scalar]
    ring

def spacing (a : ι → ℂ) (u : ι) : List ι → ℝ
  | [] => 1
  | j::L => ‖a u-a j‖ * spacing a u L

theorem scalar_cost (a : ι → ℂ) (i u : ι) (L : List ι) (apart : ∀ j ∈ L, a i ≠ a j) :
    ‖scalar a i u L‖ * spacing a i L = spacing a u L := by
  induction L with
  | nil => simp [scalar,spacing]
  | cons j L ih =>
    have h : ‖a i-a j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (apart j (by simp)))
    rw [scalar,spacing,spacing,norm_mul,norm_div,mul_mul_mul_comm,
      div_mul_cancel₀ _ h,ih (fun l hl => apart l (by simp [hl]))]

end Bridge251
#print axioms Bridge251.own
#print axioms Bridge251.annihilate
#print axioms Bridge251.step_filter
#print axioms Bridge251.scalar_cost
