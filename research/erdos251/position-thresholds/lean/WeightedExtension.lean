import Mathlib.Tactic
import Mathlib.Analysis.Convex.Cone.Extension

/-!
A finite, weighted Hahn--Banach argument. No strict positivity of
the weight is required. The correction vanishes wherever the weight does.
-/
noncomputable section
namespace Bridge251
open Finset
variable {ι : Type*} [Fintype ι]

def evaluate (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, w i * f i
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem evaluation (w f : ι → ℝ) : evaluate w f = ∑ i, w i * f i := rfl

def cost (a f : ι → ℝ) : ℝ := ∑ i, a i * |f i|

theorem weighted_extension (V : Submodule ℝ (ι → ℝ)) (p : (ι → ℝ) →ₗ[ℝ] ℝ)
    (a : ι → ℝ) (pos : ∀ i, 0 ≤ a i) (bound : ∀ f ∈ V, |p f| ≤ cost a f) :
    ∃ z : ι → ℝ, (∀ i, |z i| ≤ a i) ∧ ∀ f ∈ V, p f = evaluate z f := by
  classical
  have hom (c : ℝ) (hc : 0 < c) (f : ι → ℝ) : cost a (c • f) = c * cost a f := by
    simp only [cost,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hc,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  have tri (f g : ι → ℝ) : cost a (f+g) ≤ cost a f + cost a g := by
    unfold cost
    rw [← sum_add_distrib]
    exact sum_le_sum (fun i _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (pos i))
  obtain ⟨L,extL,dom⟩ := exists_extension_of_le_sublinear (p.toPMap V) (cost a)
    hom tri (fun x => (le_abs_self _).trans (bound x.val x.property))
  let e (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0
  refine ⟨fun i => L (e i),?_,?_⟩
  · intro i
    apply abs_le.mpr
    have u : L (e i) ≤ a i := by simpa [cost,e,apply_ite abs] using dom (e i)
    have v : -L (e i) ≤ a i := by simpa [cost,e,apply_ite abs] using dom (-e i)
    exact ⟨by linarith,u⟩
  · intro f hf
    have basis : (∑ i, f i • e i) = f := by
      funext j
      simp [Finset.sum_apply,e]
    have h : L f = p f := extL ⟨f,hf⟩
    rw [← h,evaluation]
    calc
      _ = L (∑ i, f i • e i) := congrArg L basis.symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

end Bridge251
#print axioms Bridge251.weighted_extension
