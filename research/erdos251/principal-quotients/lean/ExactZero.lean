import SharpCounts
import BoxMaximum

/-!
At one explicit dyadic radius, the maximum initial return
frequency and every maximizing length are known exactly for both
prime series. There is no bound on the length of the interval.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251

theorem narrower {L H : ℕ} (k : 34*(L+2)^2+34*(L+2)+51 ≤ H) :
    Box classicalTotal (pre L) H (2^L) := by
  have a := G_le_poly L
  have b : (p L:ℝ) ≤ 17*((L:ℝ)+2)^2 := Prior.nth_prime_le L
  have c : 34*((L:ℝ)+2)^2+34*((L:ℝ)+2)+51 ≤ H := by exact_mod_cast k
  have f := (Zero251.tail_height L).1
  unfold G at a
  unfold T at a f
  rw [← classicalTotal_eq] at a f
  refine ⟨by positivity,?_,?_⟩ <;> push_cast <;> linarith only [a,b,c,f]

theorem twice_box {W H Q : ℕ} (g : Box classicalTotal W H Q) :
    Box total (2*W) (2*H) Q := by
  obtain ⟨h,l,u⟩ := g
  have y : total = 2*classicalTotal := by rw [classicalTotal_eq];ring
  rw [y]
  refine ⟨h,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]
    exact mul_le_mul_of_nonneg_left l (by norm_num)
  · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left u (by norm_num)

set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def firstReturn := Panels.finish.2.2
def targetReturn := Doubled.finish.2.2

theorem exact_counts :
    2^40989 < targetReturn ∧ targetReturn < 2^40990 ∧ firstReturn=2*targetReturn :=
  by decide +kernel

theorem precise_box : Box classicalTotal literal (2^38) (2^82025) := by
  rw [← real_prefix]
  exact narrower (by decide +kernel)

theorem standard_maximum : SharpZero classicalTotal (1/2^40992) firstReturn := by
  have a : Regular Panels.seed := start_regular 3
  have t := Panels.full.regular a
  have h := precise_box.maximum (B:=2^40992) (by decide +kernel) t.2.1 t.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem pinned_maximum : SharpZero total (1/2^40992) targetReturn := by
  have a : Regular Doubled.seed := start_regular 7
  have t := Doubled.full.regular a
  have h := (twice_box precise_box).maximum (B:=2^40992) (by decide +kernel) t.2.1 t.1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

end Principal251
#print axioms Principal251.narrower
#print axioms Principal251.twice_box
#print axioms Principal251.exact_counts
#print axioms Principal251.precise_box
#print axioms Principal251.standard_maximum
#print axioms Principal251.pinned_maximum
