import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Two first rows agreeing on the existing pivots give a determinant
increment exactly equal to one new gap times the existing minor.
-/
noncomputable section
namespace Erase251
open Finset

theorem det_change {n : ℕ} (M P : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (tail : ∀ i j, M (Fin.succ i) j = P (Fin.succ i) j)
    (other : ∀ j, M 0 (Fin.succ j) = P 0 (Fin.succ j)) :
    M.det - P.det =
      (M 0 0-P 0 0)*(M.submatrix Fin.succ Fin.succ).det := by
  have same (j : Fin (n+1)) :
      M.submatrix Fin.succ j.succAbove = P.submatrix Fin.succ j.succAbove := by
    ext i k
    exact tail _ _
  rw [Matrix.det_succ_row_zero M,Matrix.det_succ_row_zero P,← sum_sub_distrib,
    Fin.sum_univ_succ]
  have van (j : Fin n) :
      (-1:ℝ)^(j.succ:ℕ)*M 0 j.succ*(M.submatrix Fin.succ j.succ.succAbove).det -
      (-1:ℝ)^(j.succ:ℕ)*P 0 j.succ*(P.submatrix Fin.succ j.succ.succAbove).det = 0 := by
    rw [other j,same,sub_self]
  have e := same 0
  rw [Fin.succAbove_zero] at e
  simp only [van,sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,e]
  ring

variable {α ι : Type*}

def blockMatrix (f : α → ι → ℝ) (y : ι → ℝ) {n : ℕ}
    (x : Fin n → α) (u : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => f (x i) (u j) - y (u j)

theorem append_pivot (f : α → ι → ℝ) (y : ι → ℝ) {n : ℕ}
    (x : Fin n → α) (u : Fin n → ι) (a b : α) (v : ι)
    (same : ∀ j, f a (u j) = f b (u j)) :
    (blockMatrix f y (Fin.cons a x) (Fin.cons v u)).det -
      (blockMatrix f y (Fin.cons b x) (Fin.cons v u)).det =
      (f a v - f b v) * (blockMatrix f y x u).det := by
  let M := blockMatrix f y (Fin.cons a x) (Fin.cons v u)
  let P := blockMatrix f y (Fin.cons b x) (Fin.cons v u)
  have tail (i : Fin n) (j : Fin (n+1)) : M i.succ j = P i.succ j := by
    simp only [M,P,blockMatrix,Matrix.of_apply,Fin.cons_succ]
  have other (j : Fin n) : M 0 j.succ = P 0 j.succ := by
    simp only [M,P,blockMatrix,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,same]
  have sub : M.submatrix Fin.succ Fin.succ = blockMatrix f y x u := by
    ext i j
    simp only [M,blockMatrix,Matrix.submatrix_apply,Matrix.of_apply,Fin.cons_succ]
  have e := det_change M P tail other
  rw [sub] at e
  refine e.trans ?_
  simp only [M,P,blockMatrix,Matrix.of_apply,Fin.cons_zero,sub_sub_sub_cancel_right]

end Erase251
#print axioms Erase251.det_change
#print axioms Erase251.append_pivot
