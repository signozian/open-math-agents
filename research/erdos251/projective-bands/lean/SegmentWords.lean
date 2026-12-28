import BandCriterion

/-!
Every finite word between two prefix cuts ends in an odd label.
This odd numerator is the extra divisibility information available
when comparing distant rows of the same fractional linear rule.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def spanWord (i j : ℕ) : ℤ := bits j - (2:ℤ)^(2*j-2*i)*bits i

variable {i j n k : ℕ}

theorem span_word (a : i ≤ j) :
    (spanWord i j:ℝ) = 2^(2*j)*(refSum j-refSum i) := by
  rw [spanWord]
  push_cast
  rw [← unroll,← unroll,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : 2*i ≤ 2*j),mul_sub]

theorem span_odd (a : i < j) : Odd (spanWord i j) := by
  have v : Odd (bits j:ℤ) := by exact_mod_cast bits_odd (by omega : 0 < j)
  exact v.sub_even ((even_two.pow_of_ne_zero (by omega : 2*j-2*i ≠ 0)).mul_right _)

theorem span_pos (a : i < j) : 0 < spanWord i j := by
  rw [← Int.cast_pos (R:=ℝ),span_word a.le]
  exact mul_pos (by positivity) (sub_pos.mpr (reference_strict a))

theorem short_word (n : ℕ) : spanWord n (n+1) = rise n := by
  apply Int.cast_injective (α:=ℝ)
  rw [span_word (by omega),increment,Int.cast_natCast]

theorem shifted_word (a : i ≤ j) (b : j ≤ k) :
    spanWord i k=2^(2*k-2*j)*spanWord i j+spanWord j k := by
  rw [spanWord,spanWord,spanWord,mul_sub,← mul_assoc,← pow_add,
    show 2*k-2*j+(2*j-2*i)=2*k-2*i by omega]
  ring

theorem odd_cancel_power {w u : ℤ} (a : Odd w) (v : (2:ℤ)^k ∣ w*u) :
    (2:ℤ)^k ∣ u := by
  have h : ((2^k:ℕ):ℤ) ∣ w*u := by exact_mod_cast v
  have b := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at b
  have z := ((Nat.coprime_two_left.mpr a.natAbs).pow_left k).dvd_of_dvd_mul_left b
  exact_mod_cast Int.ofNat_dvd_left.mpr z

end Projective251
#print axioms Projective251.span_word
#print axioms Projective251.span_odd
#print axioms Projective251.span_pos
#print axioms Projective251.short_word
#print axioms Projective251.shifted_word
#print axioms Projective251.odd_cancel_power
