import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic

/-!
Positive representation on the permitted rows of a finite table.
We extend a functional on a subspace of tests that includes the constants.
-/
noncomputable section
namespace Joint251
open Finset LinearMap
variable {Ω : Type*} [Fintype Ω]

def allowedCone (C : Ω → Prop) : PointedCone ℝ (Ω → ℝ) where
  carrier := {f | ∀ x, C x → 0 ≤ f x}
  zero_mem' := fun _ _ => le_rfl
  add_mem' := by
    intro f g hf hg x hx
    exact add_nonneg (hf x hx) (hg x hx)
  smul_mem' := by
    intro c f h x hx
    exact mul_nonneg c.property (h x hx)

def mass (a f : Ω → ℝ) := ∑ x, a x * f x

theorem represent (V : Submodule ℝ (Ω → ℝ)) (one : (fun _ => (1:ℝ)) ∈ V)
    (C : Ω → Prop) (F : V →ₗ[ℝ] ℝ)
    (pos : ∀ f : V, (∀ x, C x → 0 ≤ f.val x) → 0 ≤ F f) :
    ∃ b : Ω → ℝ, (∀ x, 0 ≤ b x) ∧ (∀ x, ¬ C x → b x = 0) ∧
      ∀ f : V, mass b f.val = F f := by
  classical
  have dense (y : Ω → ℝ) : ∃ f : V, (f : Ω → ℝ) + y ∈ allowedCone C := by
    obtain ⟨t,ht⟩ := (Set.finite_range (fun x => -y x)).bddAbove
    refine ⟨⟨t • (fun _ => (1:ℝ)), V.smul_mem t one⟩, ?_⟩
    intro x _
    have up : -y x ≤ t := ht (Set.mem_range_self x)
    change 0 ≤ t * 1 + y x
    linarith
  obtain ⟨g,hg,nonneg⟩ := riesz_extension (allowedCone C) ⟨V,F⟩
    pos dense
  let e (x : Ω) : Ω → ℝ := fun u => if u = x then 1 else 0
  have plus (x : Ω) : 0 ≤ g (e x) := by
    apply nonneg
    intro u _
    simp only [e]
    split <;> norm_num
  refine ⟨fun x => g (e x), plus, ?_, ?_⟩
  · intro x hx
    have minus : 0 ≤ g (-e x) := by
      apply nonneg
      intro u hu
      have ne : u ≠ x := fun eq => hx (eq ▸ hu)
      simp [e,ne]
    rw [map_neg] at minus
    linarith [plus x]
  · rintro ⟨f,hf⟩
    have decomp : (∑ x, f x • e x) = f := by
      ext u
      simp [Finset.sum_apply,e]
    have eq := congrArg g decomp
    simp only [map_sum,map_smul,smul_eq_mul] at eq
    have same : g f = F ⟨f,hf⟩ := hg ⟨f,hf⟩
    rw [same] at eq
    exact (sum_congr rfl (fun x _ => mul_comm _ _)).trans eq

theorem extend (V : Submodule ℝ (Ω → ℝ)) (one : (fun _ => (1:ℝ)) ∈ V)
    (C : Ω → Prop) (a : Ω → ℝ)
    (pos : ∀ f ∈ V, (∀ x, C x → 0 ≤ f x) → 0 ≤ mass a f) :
    ∃ b : Ω → ℝ, (∀ x, 0 ≤ b x) ∧ (∀ x, ¬ C x → b x = 0) ∧
      ∀ f ∈ V, mass b f = mass a f := by
  classical
  let F : V →ₗ[ℝ] ℝ :=
    { toFun := fun f => mass a f
      map_add' := by intro f g; simp [mass,mul_add,sum_add_distrib]
      map_smul' := by
        intro t f
        simp only [mass, Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply,
          smul_eq_mul,mul_sum]
        exact sum_congr rfl fun x _ => by ring }
  obtain ⟨b,hb,zero,test⟩ := represent V one C F (fun f => pos f f.property)
  exact ⟨b,hb,zero,fun f hf => test ⟨f,hf⟩⟩

end Joint251
#print axioms Joint251.represent
#print axioms Joint251.extend
