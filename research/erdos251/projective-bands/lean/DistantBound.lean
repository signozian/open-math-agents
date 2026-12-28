import PowerDemand

/-!
An arbitrary pair of approximants costs at most a polynomial
in the lower index times a single power of two in the distance.
This is smaller than the squared power demanded by a long run.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {n i j k : ℕ} {c d : Point}

theorem distant_error (l : j ≤ i+k) (a : c.tracks i) (b : d.tracks j) :
    (d.q:ℝ)*|(c.q:ℝ)*refSum i-c.a| ≤ 16*2^k := by
  have w : (d.q:ℝ) ≤ 16*2^k*lengthAt i := by
    have u : (d.q:ℝ) ≤ 16*2^(k+i) := by
      exact_mod_cast b.1.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : j ≤ k+i)))
    rw [pow_add,← mul_assoc] at u
    exact u.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast basic_price i : (2:ℝ)^i ≤ lengthAt i) (by positivity))
  apply (mul_le_mul_of_nonneg_right w (abs_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) a.2

theorem distant_main (l : i ≤ j) (a : c.tracks i) (b : d.tracks j) :
    (c.q:ℝ)*d.q*(refSum j-refSum i) ≤ 256*2^(j-i)*cap i := by
  have p : (c.q:ℝ)*d.q ≤ 256*2^(j-i)*2^(2*i) := by
    have e : (c.q:ℝ) ≤ 16*2^i := by exact_mod_cast a.1
    have f : (d.q:ℝ) ≤ 16*2^j := by exact_mod_cast b.1
    apply (mul_le_mul e f (Nat.cast_nonneg _) (by positivity)).trans
    rw [mul_assoc (256:ℝ),← pow_add,show j-i+2*i=i+j by omega,pow_add]
    exact le_of_eq (by ring)
  have v := mul_le_mul_of_nonneg_left
    (sub_le_sub (ref_limits j).2 (le_refl (refSum i)))
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c.q) (Nat.cast_nonneg (α:=ℝ) d.q))
  have w := mul_le_mul_of_nonneg_right p (sub_nonneg.mpr (ref_limits i).2)
  rw [mul_assoc _ ((2:ℝ)^(2*i)),original_length] at w
  exact v.trans (w.trans (mul_le_mul_of_nonneg_left (cap_upper i) (by positivity)))

theorem distant_bound (l : i ≤ j) (a : c.tracks i) (b : d.tracks j) :
    (det c d:ℝ) ≤ 2^(j-i)*(256*cap i+32) := by
  have x := distant_error (by omega : j ≤ i+(j-i)) a b
  have y := distant_error (by omega : i ≤ j+(j-i)) b a
  rw [det]
  push_cast
  have k := mul_le_mul_of_nonneg_left (le_abs_self ((c.q:ℝ)*refSum i-c.a))
    (Nat.cast_nonneg (α:=ℝ) d.q)
  have s := mul_le_mul_of_nonneg_left (neg_le_abs ((d.q:ℝ)*refSum j-d.a))
    (Nat.cast_nonneg (α:=ℝ) c.q)
  linarith only [distant_main l a b,k,s,x,y]

end Projective251
#print axioms Projective251.distant_error
#print axioms Projective251.distant_main
#print axioms Projective251.distant_bound
