import ArithmeticInput
import JumpLaw

/-!
A short rational witness for a failure of the simultaneous gap
record would violate the separation bound at its own denominator.
This gives a floor for every rank, without surveying those ranks.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251 Interval251

variable {b k t B : ℕ} {y : ℝ}

theorem price_room (h : b ≤ 2^k) :
    allowance 35 b*b*b ≤ 2^(3*k+7) := by
  have v : b.log2+1 ≤ 2^(k+1) := by
    rw [pow_succ]
    have l := Nat.log2_le_self b
    have u : 0 < (2:ℕ)^k := by positivity
    omega
  have z : 35*(b.log2+1)*b*b ≤ 2^6*2^(k+1)*2^k*2^k :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) v) h) h
  rw [← pow_add,← pow_add,← pow_add,show 6+(k+1)+k+k=3*k+7 by omega] at z
  exact z

theorem priced_distance (h : Separated 35 classicalTotal b) (k' : b ≤ 2^k)
    (w : Average251.clears b y) :
    1 < (2:ℝ)^(3*k+7)*|classicalTotal-y| := by
  obtain ⟨z,u⟩ := w
  have c := h z
  rw [← u,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b),← mul_assoc] at c
  exact c.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast price_room k') (abs_nonneg _))

theorem gap_from_price (h : 64 ≤ t)
    (s : ∀ b : ℕ, 0 < b → b ≤ B → Separated 35 classicalTotal b) :
    min (cutoff t) B ≤ recordGap t := by
  by_contra! bad
  obtain ⟨l,m⟩ := lt_min_iff.mp bad
  obtain ⟨d,z,j⟩ := witness_exists h l
  have e := priced_distance (s d j.pos (j.price.trans m)) (j.low.trans (cutoff_below t)) j.grid
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : 3*(55*t)+7 ≤ 501*t)) (abs_nonneg (classicalTotal-z))
  exact e.not_ge (a.trans (j.tiny h))

theorem gap_closed (h : 64 ≤ t) : min (cutoff t) (2^40990) ≤ recordGap t :=
  gap_from_price h (fun _ => closed_price)

theorem gap_large (s : StandardCheck) (h : 64 ≤ t) :
    min (cutoff t) (2^depth) ≤ recordGap t :=
  gap_from_price h (fun _ p l => (standard_bounds s p l).1)

theorem reached (v : min (cutoff t) (2^k) ≤ recordGap t) (l : 55*t-1 ≤ k) :
    recordGap t = cutoff t := by
  have p : cutoff t ≤ 2^k := Nat.pow_le_pow_right (by decide) l
  rw [min_eq_left p] at v
  exact (record_bound t).antisymm v

theorem gap_closed_max (h : 64 ≤ t) (l : t ≤ 745) : recordGap t = cutoff t :=
  reached (gap_closed h) (by omega)

theorem gap_large_max (s : StandardCheck) (h : 64 ≤ t) (l : t ≤ 39045157) :
    recordGap t = cutoff t := by
  have k : 55*t-1 ≤ depth := by unfold depth;omega
  exact reached (k:=depth) (gap_large s h) k

end Principal251
#print axioms Principal251.price_room
#print axioms Principal251.priced_distance
#print axioms Principal251.gap_from_price
#print axioms Principal251.gap_closed
#print axioms Principal251.gap_large
#print axioms Principal251.reached
#print axioms Principal251.gap_closed_max
#print axioms Principal251.gap_large_max
