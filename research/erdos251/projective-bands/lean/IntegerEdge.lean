import LongBand

/-!
A determinant compares two rational witnesses. In any four
successive rows its discrepancy from the corresponding real
difference is at most 256 times the inverse fourth power.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def det (c d : Point) : ℤ := c.q*d.a - d.q*c.a
def height (n : ℕ) : ℝ := sizeAt n
def edge (i j : ℕ) (c d : Point) : ℝ :=
  (c.q:ℝ)*d.q*(refSum j-refSum i)

variable {n i j : ℕ} {c d : Point}

theorem det_eval (c d : Point) :
    (det c d:ℝ) = (c.q:ℝ)*d.q*(d.value-c.value) := by
  rw [det]
  push_cast
  rw [← c.cancel,← d.cancel]
  ring

theorem det_sign (c d : Point) : 0 < det c d ↔ c.value < d.value := by
  have a := c.pos
  have b := d.pos
  rw [← Int.cast_pos (R:=ℝ),det_eval,mul_pos_iff_of_pos_left (by positivity),sub_pos]

theorem det_zero (c d : Point) : det c d = 0 ↔ c.value = d.value := by
  have a := c.pos
  have b := d.pos
  rw [← Int.cast_eq_zero (α:=ℝ),det_eval,
    mul_eq_zero,or_iff_right (by positivity : (c.q:ℝ)*d.q ≠ 0),sub_eq_zero,eq_comm]

theorem height_mono : Monotone height := by
  intro x y h
  unfold height
  exact_mod_cast (show sizeAt x ≤ sizeAt y from p_strictMono.monotone (by omega))

theorem height_large (n : ℕ) : 1 ≤ height n := by
  unfold height
  exact_mod_cast size_pos n

theorem step_error (l : n ≤ i) (r : j ≤ n+3) (a : c.tracks i) (b : d.tracks j) :
    height n^4 * d.q * |(c.q:ℝ)*refSum i-c.a| ≤ 128 := by
  have f : (d.q:ℝ) ≤ 128*2^i := by
    have v : (d.q:ℝ) ≤ 16*2^j := by exact_mod_cast b.1
    have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : j ≤ i+3)
    rw [pow_add] at e
    linarith only [v,e]
  have z : height n^4 * d.q ≤ 128*lengthAt i := by
    have p : 0 ≤ height n := le_trans (by norm_num) (height_large n)
    have w := mul_le_mul (pow_le_pow_left₀ p (height_mono l) 4) f
      (Nat.cast_nonneg _) (by unfold height;positivity)
    rw [lengthAt]
    push_cast
    unfold height at w ⊢
    linarith only [w]
  have x := mul_le_mul_of_nonneg_right z (abs_nonneg ((c.q:ℝ)*refSum i-c.a))
  linarith only [x,a.2]

theorem edge_error (l : n ≤ i) (r : i ≤ n+3) (s : n ≤ j) (v : j ≤ n+3)
    (a : c.tracks i) (b : d.tracks j) :
    height n^4*|(det c d:ℝ)-edge i j c d| ≤ 256 := by
  have u := step_error l v a b
  have w := step_error s r b a
  rw [det,edge]
  push_cast
  have x : 0 ≤ height n^4 * d.q := by unfold height;positivity
  have y : 0 ≤ height n^4 * c.q := by unfold height;positivity
  have z : 0 ≤ height n^4 := by unfold height;positivity
  rw [← abs_of_nonneg z,← abs_mul,abs_le]
  constructor <;> linarith only [u,w,
    mul_le_mul_of_nonneg_left (le_abs_self ((c.q:ℝ)*refSum i-c.a)) x,
    mul_le_mul_of_nonneg_left (neg_le_abs ((c.q:ℝ)*refSum i-c.a)) x,
    mul_le_mul_of_nonneg_left (le_abs_self ((d.q:ℝ)*refSum j-d.a)) y,
    mul_le_mul_of_nonneg_left (neg_le_abs ((d.q:ℝ)*refSum j-d.a)) y]

end Projective251
#print axioms Projective251.det_eval
#print axioms Projective251.det_sign
#print axioms Projective251.det_zero
#print axioms Projective251.height_mono
#print axioms Projective251.height_large
#print axioms Projective251.step_error
#print axioms Projective251.edge_error
