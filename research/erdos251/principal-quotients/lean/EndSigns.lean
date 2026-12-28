import PackedQuotients
import FixedTail

/-!
A single signed check at each endpoint controls a whole real
interval. The prime tail gives the required interval uniformly.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251 Zero251

def Box (x : ℝ) (W H Q : ℕ) : Prop :=
  0 < Q ∧ (W:ℝ) ≤ Q*x ∧ (Q:ℝ)*x ≤ W+H

variable {W Q H L : ℕ} {x : ℝ} {u v : Col}

theorem original_box (l : 100*(L+2)^2 ≤ H) :
    Box classicalTotal (pre L) H (2^L) := by
  obtain ⟨a,b⟩ := tail_height L
  have y : 100*((L:ℝ)+2)^2 ≤ H := by exact_mod_cast l
  unfold T at a b
  rw [← classicalTotal_eq] at a b
  refine ⟨by positivity,?_,?_⟩ <;> push_cast <;> linarith only [a,b,y]

theorem Box.straddle (h : Box x W H Q)
    (a : Q*v.1 < W*v.2) (b : (u.2+v.2)*(W+H) < Q*(u.1+v.1)) :
    Straddle x u v := by
  have p : (0:ℝ)<Q := Nat.cast_pos.mpr h.1
  have r : (Q:ℝ)*v.1 < W*v.2 := by exact_mod_cast a
  have s : ((u.2:ℝ)+v.2)*(W+H) < Q*(u.1+(v.1:ℝ)) := by exact_mod_cast b
  have e : 0 < err x v := by
    apply pos_of_mul_pos_right _ p.le
    unfold err
    linarith only [r,mul_le_mul_of_nonneg_right h.2.1 (Nat.cast_nonneg (α:=ℝ) v.2)]
  have f : err x u + err x v < 0 := by
    apply neg_of_mul_neg_left _ p.le
    unfold err
    linarith only [s,mul_le_mul_of_nonneg_left h.2.2 (show (0:ℝ) ≤ (u.2:ℝ)+v.2 by positivity)]
  have d : err x u < 0 := by linarith only [f,e]
  refine ⟨mul_neg_of_neg_of_pos d e,?_⟩
  rw [abs_of_pos e,abs_of_neg d]
  linarith only [f]

end Principal251
#print axioms Principal251.original_box
#print axioms Principal251.Box.straddle
