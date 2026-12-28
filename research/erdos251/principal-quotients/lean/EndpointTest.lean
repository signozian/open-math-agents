import EndSigns

/-!
Two finite inequalities verify a strict failure of an integer
coefficient. The opposite inequality follows from the full product.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {W H Q b p C : ℕ} {x : ℝ}

theorem Box.upper (h : Box x W H Q)
    (e : b*(W+H) < Q*p)
    (g : allowance C b*b*(Q*p-b*W) < Q) :
    (allowance C b:ℝ)*b*|(b:ℝ)*x-p| < 1 := by
  have l : b*W ≤ Q*p := (le_trans (Nat.mul_le_mul_left b (Nat.le_add_right _ _)) e.le)
  have k : (b:ℝ)*(W+H) < Q*(p:ℝ) := by exact_mod_cast e
  have r := (Nat.cast_lt (α:=ℝ)).mpr g
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub l,Nat.cast_mul,Nat.cast_mul] at r
  have y : (0:ℝ) < Q := Nat.cast_pos.mpr h.1
  have z : (b:ℝ)*x-p < 0 := by
    apply neg_of_mul_neg_left _ y.le
    linarith only [k,mul_le_mul_of_nonneg_left h.2.2 (Nat.cast_nonneg (α:=ℝ) b)]
  rw [abs_of_neg z]
  apply lt_of_mul_lt_mul_left _ y.le
  have s : (Q:ℝ)*-((b:ℝ)*x-p) ≤ Q*p-(b:ℝ)*W := by
    linarith only [mul_le_mul_of_nonneg_left h.2.1 (Nat.cast_nonneg (α:=ℝ) b)]
  rw [mul_one,mul_left_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left s (by positivity)) r

theorem range_from_endpoint {U V : Basis} (a : U.2.2 = 1)
    (u : Regular U) (w : Covers C U V) (g : Straddle x V.1 V.2)
    (s : 0 < b) (t : b < V.2.2) :
    Separated C x b := by
  exact ((w u).2.2 x g).2 b (by rw [a];exact s) t

end Principal251
#print axioms Principal251.Box.upper
#print axioms Principal251.range_from_endpoint
