import EdgeProducts

/-!
Use one common scale for a pair of rows in the four-point test.
The local estimates below are independent of the other two rows.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

structure Link (n i j : ℕ) (c d : Point) : Prop where
  first : n ≤ i
  last : j ≤ n+3
  lt : i < j
  left : c.tracks i
  right : d.tracks j

variable {n i j k l : ℕ} {c d e f : Point}

theorem late_height (h : 1000000000000 ≤ n) : 1000000000000 ≤ height n := by
  have z : 2*n+6+2 ≤ sizeAt n := Nat.add_two_le_nth_prime (2*n+6)
  unfold height
  exact_mod_cast (show 1000000000000 ≤ sizeAt n by omega)

theorem Link.error (a : Link n i j c d) :
    height n^4*|(det c d:ℝ)-edge i j c d| ≤ 256 :=
  edge_error a.first (a.lt.le.trans a.last) (a.first.trans a.lt.le) a.last a.left a.right

theorem Link.weak (a : Link n i j c d) (h : 1000000000000 ≤ n) :
    c.value ≤ d.value := by
  by_contra! z
  have p := (det_sign d c).mpr z
  have v : (1:ℝ) ≤ (det d c:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ det d c by omega)
  have w : (det d c:ℝ) = -(det c d:ℝ) := by simp [det]
  have f : 1 ≤ |(det c d:ℝ)-edge i j c d| := by
    apply le_trans _ (neg_le_abs _)
    linarith only [w,v,edge_positive a.lt c d]
  have b := mul_le_mul_of_nonneg_left f (show 0 ≤ height n^4 by unfold height;positivity)
  have g := pow_le_pow_left₀ (by norm_num) (late_height h) 4
  linarith only [b,g,a.error]

theorem Link.magnitude (a : Link n i j c d) :
    |edge i j c d| ≤ 36864*height n := by
  rw [abs_of_pos (edge_positive a.lt c d)]
  exact edge_height a.first a.lt a.last a.left a.right

theorem Link.word (a : Link n i j c d) :
    |(wordDelta n i j:ℝ)| ≤ 144*height n := by
  rw [abs_of_pos (by exact_mod_cast delta_positive a.lt a.last : (0:ℝ)<wordDelta n i j)]
  exact delta_height a.first a.lt a.last

theorem Link.product (a : Link n i j c d) (b : Link n k l e f) :
    height n^4*|(det c d:ℝ)*det e f-edge i j c d*edge k l e f| ≤ 20000000*height n :=
  product_margin (height_large n) a.magnitude b.magnitude a.error b.error

end Projective251
#print axioms Projective251.late_height
#print axioms Projective251.Link.error
#print axioms Projective251.Link.weak
#print axioms Projective251.Link.magnitude
#print axioms Projective251.Link.word
#print axioms Projective251.Link.product
