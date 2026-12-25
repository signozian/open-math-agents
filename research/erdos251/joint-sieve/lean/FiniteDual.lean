import LawExtension

/-!
A finite positive representation for the interpolation program.
Restriction to the range resolves dependent linear constraints.
-/
noncomputable section
namespace Joint251
open Finset

theorem finite_dual {A B : Type*} [AddCommGroup A] [Module ℝ A]
    (f : A →ₗ[ℝ] (B → ℝ)) (g : A →ₗ[ℝ] ℝ) (s : Finset B)
    (pos : ∀ x, (∀ i ∈ s, 0 ≤ f x i) → 0 ≤ g x)
    (one : ∃ w, ∀ i ∈ s, f w i = 1) :
    ∃ b : B → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x, g x = ∑ i ∈ s, b i * f x i := by
  classical
  let F : A →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun x i => f x i
      map_add' := by intro x y; ext; simp
      map_smul' := by intro a x; ext; simp }
  have mono (x y : A) (h : F x ≤ F y) : g x ≤ g y := by
    rw [← sub_nonneg,← map_sub]
    refine pos _ fun i hi => ?_
    rw [map_sub, Pi.sub_apply, sub_nonneg]
    exact h ⟨i,hi⟩
  have same (x y : A) (h : F x = F y) : g x = g y := le_antisymm
    (mono x y h.le) (mono y x h.ge)
  choose a ha using fun y : F.range =>
    (show ∃ x, F x = y.val from y.property)
  let G : F.range →ₗ[ℝ] ℝ :=
    { toFun := fun y => g (a y)
      map_add' := by
        intro y z
        rw [← map_add]
        apply same
        rw [ha,map_add,ha,ha]
        rfl
      map_smul' := by
        intro c y
        rw [RingHom.id_apply,← map_smul]
        apply same
        rw [ha,map_smul,ha]
        rfl }
  have unit : (fun _ => (1:ℝ)) ∈ F.range := by
    obtain ⟨w,hw⟩ := one
    exact ⟨w,funext fun i => hw i i.property⟩
  have positive (y : F.range) (hy : ∀ i, True → 0 ≤ y.val i) : 0 ≤ G y := by
    apply pos (a y)
    intro i hi
    change 0 ≤ F (a y) ⟨i,hi⟩
    rw [ha]
    exact hy _ trivial
  obtain ⟨p,hp,_,eq⟩ := represent _ unit (fun _ => True) G positive
  let b (i : B) := if h : i ∈ s then p ⟨i,h⟩ else 0
  refine ⟨b,fun i => by unfold b; split; exact hp _; exact le_rfl,?_⟩
  intro x
  rw [sum_subtype s (fun _ => Iff.rfl)]
  let y : F.range := ⟨F x,x,rfl⟩
  have ex : g x = G y := same x (a y) (ha y).symm
  rw [ex,← eq]
  unfold mass
  exact sum_congr rfl fun i _ => by simp [b,i.property,y,F]

end Joint251
#print axioms Joint251.finite_dual
