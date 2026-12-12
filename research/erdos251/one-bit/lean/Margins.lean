import Aggregates

/-!
A one-bit excess above two percentage points at one width, and an
average excess above eight percentage points at two related widths.
The same sample and the same table of deadlines work for both bounds.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251
open BandLength251 (length)
open Boundary251 (multiplier)

structure Scale (j a : ℕ) : Prop where
  large : 10000 ≤ a
  lower : 12*(a:ℝ)*(2:ℝ)^j ≤ length j
  upper : (length j:ℝ) ≤ (121/10)*(a:ℝ)*(2:ℝ)^j

def gain (j a t : ℕ) (S : Finset ℕ) :=
  8*(a:ℝ)*number j t S - number j t (band j)

def diff (j t : ℕ) (S : Finset ℕ) :=
  proportion j t S - proportion j t (band j)

theorem gain_le (j a t : ℕ) (S : Finset ℕ) (cal : Scale j a) (cover : Covers j S)
    (thin : 2*S.card ≤ 3*2^j) :
    gain j a t S ≤ (length j:ℝ)*diff j t S := by
  have sp : 0 < (S.card:ℝ) := by exact_mod_cast
    (lt_of_lt_of_le (by positivity) (population_lower cover))
  have p : 0 < a := by have := cal.large;omega
  have lp : 0 < (length j:ℝ) := lt_of_lt_of_le (by positivity) cal.lower
  have z : 2*(S.card:ℝ) ≤ 3*(2:ℝ)^j := by exact_mod_cast thin
  have h : 8*(a:ℝ)*S.card ≤ length j := by
    linarith only [cal.lower,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) a)]
  rw [gain,diff,proportion,proportion,size,mul_sub,mul_div_cancel₀ _ lp.ne',
    ← mul_div_assoc]
  apply sub_le_sub_left' _ _
  rw [le_div_iff₀ sp]
  linarith only [mul_le_mul_of_nonneg_right h (nonnegative j t S)]
  where
    sub_le_sub_left' {x y : ℝ} (h : x ≤ y) (z : ℝ) : x-z ≤ y-z := by linarith

theorem error_bounds (j a : ℕ) (hj : 32 ≤ j) (cal : Scale j a)
    (big : 150000 ≤ multiplier j) :
    10000*(a:ℝ) ≤ a*2^j ∧ 10000*(2:ℝ)^j ≤ a*2^j ∧
    10000*(a:ℝ)*allowance j ≤ a*2^j ∧
    9999*(a:ℝ)*2^j ≤ 10000*a*keep j ∧ (1:ℝ) ≤ a*2^j := by
  have time := tail_room j hj
  have n : (10000:ℝ) ≤ 2^j := by exact_mod_cast (show 10000 ≤ (2:ℕ)^j by omega)
  have ap : (10000:ℝ) ≤ a := by exact_mod_cast cal.large
  have aa : 0 ≤ (a:ℝ) := by positivity
  have room : (9999:ℝ)*2^j ≤ 10000*(keep j:ℝ) := by
    exact_mod_cast (show 9999*2^j ≤ 10000*keep j by unfold keep;omega)
  have low : 15/(multiplier j:ℝ) ≤ 1/10000 := by
    rw [div_le_iff₀ (by exact_mod_cast Boundary251.positive j)]
    linarith only [show (150000:ℝ) ≤ multiplier j by exact_mod_cast big]
  have small : allowance j ≤ (2:ℝ)^j*(1/10000) :=
    (costs_low j (by omega)).trans (mul_le_mul_of_nonneg_left low (by positivity))
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left n aa]
  · exact mul_le_mul_of_nonneg_right ap (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left small aa]
  · linarith only [mul_le_mul_of_nonneg_left room aa]
  · linarith only [mul_le_mul_of_nonneg_left n aa,ap]

theorem single_margin (j a : ℕ) (S : Finset ℕ) (hj : 32 ≤ j)
    (cal : Scale j a) (cover : Covers j S) (big : 150000 ≤ multiplier j)
    (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    (length j:ℝ)/50 < gain j a (7*a) S := by
  have hit := mul_le_mul_of_nonneg_left (restricted j (7*a) S hj cover integral)
    (Nat.cast_nonneg (α:=ℝ) a)
  have ample := room_lower j (7*a) hj
  have total := ordinary j (7*a) hj integral
  push_cast at ample total
  obtain ⟨e1,e2,e3,e4,e5⟩ := error_bounds j a hj cal big
  have pos : 0 < a := by have := cal.large;omega
  have np : 0 < (a:ℝ)*2^j := by positivity
  have one : (1:ℝ) ≤ a := by exact_mod_cast pos
  unfold gain
  linarith only [hit,area_one j a,ample,total,cal.upper,e1,e2,e3,e4,e5,np,one]

theorem double_margin (j a : ℕ) (S : Finset ℕ) (hj : 32 ≤ j)
    (cal : Scale j a) (cover : Covers j S) (big : 150000 ≤ multiplier j)
    (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    (4/25:ℝ)*length j < gain j a (6*a) S + gain j a (9*a) S := by
  have hit (t : ℕ) := mul_le_mul_of_nonneg_left (restricted j t S hj cover integral)
    (Nat.cast_nonneg (α:=ℝ) a)
  have ample := room_lower j (9*a) hj
  have left := ordinary j (6*a) hj integral
  have right := ordinary j (9*a) hj integral
  push_cast at ample left right
  obtain ⟨e1,e2,e3,e4,e5⟩ := error_bounds j a hj cal big
  have pos : 0 < a := by have := cal.large;omega
  have np : 0 < (a:ℝ)*2^j := by positivity
  have one : (1:ℝ) ≤ a := by exact_mod_cast pos
  unfold gain
  linarith only [hit (6*a),hit (9*a),area_two j a,ample,left,right,cal.upper,
    e1,e2,e3,e4,e5,np,one]

#print axioms Boolean251.gain_le
#print axioms Boolean251.single_margin
#print axioms Boolean251.double_margin
end Boolean251
