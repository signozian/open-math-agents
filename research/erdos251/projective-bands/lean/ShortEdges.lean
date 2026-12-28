import LiteralSteps

/-!
The same clearing power works for each pair of the four indices.
The resulting positive integers are small even at huge input ranks.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def indexWord (n i : ℕ) : ℤ := 2^(2*(n+3)-2*i)*(bits i:ℤ)
def wordDelta (n i j : ℕ) := indexWord n j-indexWord n i

variable {n i j : ℕ}

theorem index_eval (h : i ≤ n+3) :
    (indexWord n i:ℝ) = scale n*refSum i := by
  rw [indexWord]
  push_cast
  rw [← unroll,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : 2*i ≤ 2*(n+3)),scale]

theorem delta_eval (l : i ≤ n+3) (r : j ≤ n+3) :
    (wordDelta n i j:ℝ) = scale n*(refSum j-refSum i) := by
  rw [wordDelta,Int.cast_sub,index_eval l,index_eval r,mul_sub]

theorem delta_positive (h : i < j) (r : j ≤ n+3) : 0 < wordDelta n i j := by
  rw [← Int.cast_pos (R:=ℝ),delta_eval (by omega) r]
  exact mul_pos (scale_pos _) (sub_pos.mpr (reference_strict h))

theorem full_three (n : ℕ) : scale n * (refSum (n+3)-refSum n) ≤ 144 * height n := by
  have a := short_step (i:=n) (n:=n) le_rfl (by omega)
  have b := short_step (i:=n+1) (n:=n) (by omega) (by omega)
  have c := short_step (i:=n+2) (n:=n) (by omega) (by omega)
  linarith only [a,b,c]

theorem delta_height (l : n ≤ i) (h : i < j) (r : j ≤ n+3) :
    (wordDelta n i j:ℝ) ≤ 144 * height n := by
  rw [delta_eval (by omega) r]
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub (reference_strict.monotone r) (reference_strict.monotone l))
    (scale_pos n).le).trans (full_three n)

variable {c d : Point}

theorem denom_product (v : i ≤ n+3) (r : j ≤ n+3) (a : c.tracks i) (b : d.tracks j) :
    (c.q:ℝ)*d.q ≤ 256 * scale n := by
  have u : (c.q:ℝ) ≤ 16*2^(n+3) := by
    exact_mod_cast a.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) v))
  have w : (d.q:ℝ) ≤ 16*2^(n+3) := by
    exact_mod_cast b.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) r))
  rw [scale,two_mul,pow_add]
  linarith only [mul_le_mul u w (Nat.cast_nonneg (α:=ℝ) d.q) (by positivity)]

theorem edge_positive (h : i < j) (c d : Point) : 0 < edge i j c d :=
  mul_pos (mul_pos (Nat.cast_pos.mpr c.pos) (Nat.cast_pos.mpr d.pos))
    (sub_pos.mpr (reference_strict h))

theorem edge_height (l : n ≤ i) (h : i < j) (r : j ≤ n+3)
    (a : c.tracks i) (b : d.tracks j) : edge i j c d ≤ 36864*height n := by
  have u := mul_le_mul_of_nonneg_right (denom_product (by omega) r a b)
    (sub_nonneg.mpr (reference_strict h).le)
  have z := delta_height l h r
  rw [delta_eval (by omega) r] at z
  unfold edge
  linarith only [u,z]

end Projective251
#print axioms Projective251.index_eval
#print axioms Projective251.delta_eval
#print axioms Projective251.delta_positive
#print axioms Projective251.full_three
#print axioms Projective251.delta_height
#print axioms Projective251.denom_product
#print axioms Projective251.edge_positive
#print axioms Projective251.edge_height
