import CubeCount
import MaskMinor

/-!
Extract one family of pivot columns and use it to count every
translated box. The center and half-width may be chosen after the
row selection. This is the finite geometric input to the prime
tuple argument.
-/
noncomputable section
namespace Erase251
open Finset

theorem coeff_unit {b : ℝ} (h : 1 < b) (A : Finset ℕ) (i : ℕ) :
    0 ≤ coeff b A i ∧ coeff b A i ≤ 1 := by
  have p : 0 < b := by linarith
  unfold coeff
  split
  · exact ⟨le_rfl,by norm_num⟩
  · exact ⟨by positivity,div_le_one_of_le₀ (one_le_pow₀ h.le) (by positivity)⟩

def pivotMatrix {n : ℕ} (b : ℝ) (C : Finset ℕ) (u : ℕ)
    (x : Fin n → Finset ℕ) (v : Fin n → Fin u) :=
  blockMatrix (fun A (i : Fin u) => coeff b A i) (fun i => coeff b C i) x v

theorem row_cost {n u : ℕ} {b : ℝ} (h : 1 < b) (C : Finset ℕ)
    (x : Fin n → Finset ℕ) (v : Fin n → Fin u) (i : Fin n) :
    ∑ j, |pivotMatrix b C u x v i j| ≤ (n:ℝ) := by
  have one (j : Fin n) (_ : j ∈ univ) : |pivotMatrix b C u x v i j| ≤ 1 := by
    simp only [pivotMatrix,blockMatrix,Matrix.of_apply]
    have e := coeff_unit h (x i) (v j)
    have f := coeff_unit h C (v j)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  simpa using sum_le_sum one

theorem pivot_count (F : Finset (Finset ℕ)) (C : Finset ℕ) {b : ℝ} (hb : 1 < b)
    (u d : ℕ) (large : (u+1)^d < F.card)
    (distinct : ∀ A ∈ F, ∀ P ∈ F, A ≠ P → ∃ i < u,
      (i ∈ A ∧ i ∉ P) ∨ (i ∈ P ∧ i ∉ A)) :
    ∃ (x : Fin (d+1) → Finset ℕ) (v : Fin (d+1) → Fin u), (∀ i, x i ∈ F) ∧
      ∀ (S : Finset (Fin (d+1) → ℤ)) (w : ℝ), 0 ≤ w → ∀ a : Fin (d+1) → ℝ,
        (∀ y ∈ S, ∀ i, |(pivotMatrix b C u x v).mulVec (fun j => (y j:ℝ)) i - a i| ≤ w) →
          (1/b^u/2)^(d+1) * S.card ≤ (2*(w+(d+1:ℕ)))^(d+1) := by
  obtain ⟨x,v,mem,lb⟩ := mask_minor F C hb u d large distinct
  refine ⟨x,v,mem,?_⟩
  intro S w hw a hs
  have hi := boxes S (pivotMatrix b C u x v) a w (d+1:ℕ) hw (by positivity)
    (row_cost hb C x v) hs
  exact (mul_le_mul_of_nonneg_right lb (Nat.cast_nonneg _)).trans hi

end Erase251
#print axioms Erase251.row_cost
#print axioms Erase251.pivot_count
