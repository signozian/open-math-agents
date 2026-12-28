import FiniteStrip

/-!
Clearing the outer two pairs leaves an exact power of four
dividing the product of the two endpoint determinants. This
gives a second bound that uses only neighboring determinants.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {i j k l : ℕ} {r s t u : Point}

theorem pair_divisor (a : i < j) (b : j < k) (c : k < l)
    (h : sameRatio (refSum i) (refSum j) (refSum k) (refSum l)
      r.value s.value t.value u.value) :
    (2:ℤ)^(2*k-2*j) ∣ det r s*det t u := by
  apply odd_cancel_power ((span_odd (a.trans b)).mul (span_odd (b.trans c)))
  refine ⟨spanWord i j*spanWord k l*(det r t*det s u),?_⟩
  apply Int.cast_injective (α:=ℝ)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,det_eval]
  rw [span_word (a.trans b).le,span_word (b.trans c).le,span_word a.le,span_word c.le]
  have w : (2:ℝ)^(2*k)=2^(2*k-2*j)*2^(2*j) :=
    by rw [← pow_add,Nat.sub_add_cancel (by omega : 2*j ≤ 2*k)]
  rw [w]
  unfold sameRatio at h
  have v := congrArg (fun x : ℝ =>
    (2:ℝ)^(2*k-2*j)*2^(2*j)*2^(2*l)*r.q*s.q*t.q*u.q*x) h.symm
  exact Eq.trans (by ring) (v.trans (by ring))

theorem adjacent_main (a : r.tracks i) (b : s.tracks (i+1)) :
    edge i (i+1) r s ≤ 384*height i := by
  have z : (r.q:ℝ)*s.q ≤ 128*2^(2*(i+1)) := by
    have v : (r.q:ℝ) ≤ 16*2^i := by exact_mod_cast a.1
    have y : (s.q:ℝ) ≤ 16*2^(i+1) := by exact_mod_cast b.1
    apply (mul_le_mul v y (Nat.cast_nonneg _) (by positivity)).trans
    rw [two_mul,pow_add,pow_succ]
    exact le_of_eq (by ring)
  have w := mul_le_mul_of_nonneg_right z (sub_nonneg.mpr
    (reference_strict.monotone (Nat.le_succ i)))
  rw [mul_assoc (128:ℝ),increment] at w
  unfold edge
  linarith only [w,rise_bound (by omega : i < i+3)]

theorem adjacent_cost (h : 1000000000000 ≤ i) (a : r.tracks i) (b : s.tracks (i+1)) :
    (det r s:ℝ) ≤ 385*height i := by
  have v := edge_error (n:=i) le_rfl (by omega) (by omega) (by omega) a b
  have d := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (height_large i))).trans v
  linarith only [adjacent_main a b,late_height h,(abs_le.mp d).2]

end Projective251
#print axioms Projective251.pair_divisor
#print axioms Projective251.adjacent_main
#print axioms Projective251.adjacent_cost
