import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
A sign and a nonnegative integer code the dyadic size of a positive
excess. The special symbol zero is reserved for a continuation.
-/
noncomputable section
namespace Erase251
open Finset

def band (B x : ℝ) : ℤ := ⌊Real.logb 2 (x/B)⌋

def signed (z : ℤ) : ℕ := if z < 0 then 2*z.natAbs else 2*z.natAbs+1

theorem signed_pos (z : ℤ) : 0 < signed z := by
  unfold signed
  split <;> omega

theorem signed_inj : Function.Injective signed := by
  intro x y h
  unfold signed at h
  split_ifs at h <;> omega

theorem signed_bound (z : ℤ) : signed z ≤ 2*z.natAbs+1 := by
  unfold signed
  split <;> omega

variable {B x y : ℝ}

theorem band_mono (hb : 0 < B) (hx : 0 < x) (le : x ≤ y) :
    band B x ≤ band B y :=
  Int.floor_mono (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (div_pos hx hb) (div_le_div_of_nonneg_right le hb.le))

theorem band_double (hb : 0 < B) (hx : 0 < x) :
    band B (2*x) = band B x + 1 := by
  unfold band
  rw [mul_div_assoc,Real.logb_mul (by norm_num : (2:ℝ) ≠ 0) (div_pos hx hb).ne',
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),add_comm,Int.floor_add_one]

theorem separate (hb : 0 < B) (hx : 0 < x) (h : 2*x ≤ y) :
    signed (band B x) ≠ signed (band B y) := by
  intro e
  have u := band_mono hb (by positivity) h
  rw [band_double hb hx,signed_inj e] at u
  omega

theorem band_lower (hb : 0 < B) (hx : 0 < x) {k : ℕ}
    (h : (k:ℤ) ≤ band B x) : (2:ℝ)^k * B ≤ x := by
  have p : (k:ℝ) ≤ Real.logb 2 (x/B) := by
    simpa using (Int.cast_le.mpr h : ((k:ℤ):ℝ) ≤ (band B x:ℝ)).trans
      (Int.floor_le _)
  have q := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (div_pos hx hb)).mp p
  rw [Real.rpow_natCast] at q
  exact (le_div_iff₀ hb).mp q

def lowCost (B : ℝ) (b : ℕ) (x : ℝ) := (-band B x-b).toNat

theorem low_mono (b : ℕ) (hb : 0 < B) (hx : 0 < x) (le : x ≤ y) :
    lowCost B b y ≤ lowCost B b x := by
  have h := band_mono hb hx le
  unfold lowCost
  omega

theorem signed_price (b : ℕ) (hb : 0 < B) (hx : 0 < x) :
    (signed (band B x):ℝ) ≤ 2*b + 1 + 2*(lowCost B b x:ℝ) +
      2*x/((2:ℝ)^b*B) := by
  let k := (band B x - b).toNat
  have kbound : (k:ℝ) ≤ x/((2:ℝ)^b*B) := by
    by_cases z : k = 0
    · rw [z,Nat.cast_zero]; positivity
    have l : ((b+k:ℕ):ℤ) ≤ band B x := by unfold k at *; omega
    have v := band_lower hb hx l
    rw [pow_add] at v
    have h : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^b*B by positivity)]
  have r : signed (band B x) ≤ 2*b+1+2*lowCost B b x+2*k := by
    have bnd := signed_bound (band B x)
    unfold lowCost k
    omega
  have r' : (signed (band B x):ℝ) ≤ 2*b+1+2*(lowCost B b x:ℝ)+2*k := by exact_mod_cast r
  rw [mul_div_assoc]
  linarith

end Erase251
#print axioms Erase251.separate
#print axioms Erase251.signed_price
