import OrbitBox

/-!
The constant unit-height path has a unique maximum at rank 57,478.
Keep its exact value as a difference of a specified integer and
the unmodified irrationality target times a power of two.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Principal251

def center := literal / scale 57478+1

def peak := (center:ℝ)-phase 57478

set_option exponentiation.threshold 262144
set_option maxHeartbeats 2400000

theorem peak_bounds : cut < peak ∧ peak < 1/2 := by
  have f : 4999989*scale 57478 + 10000000*(literal+2^38) <
      10000000*(center*scale 57478) ∧
      2*(center*scale 57478) < 2*literal+scale 57478 := by decide +kernel
  obtain ⟨h,l,r⟩ := orbit_box (n:=57478) (by decide)
  have a : 4999989*(scale 57478:ℝ) + 10000000*(literal+(2:ℝ)^38) <
      10000000*(center*(scale 57478:ℝ)) := by exact_mod_cast f.1
  have b : 2*(center*(scale 57478:ℝ)) < 2*literal+(scale 57478:ℝ) := by
    exact_mod_cast f.2
  rw [Nat.cast_pow,Nat.cast_ofNat] at r
  have t : (0:ℝ)<scale 57478 := by exact_mod_cast h
  unfold cut peak
  constructor <;> apply (mul_lt_mul_iff_right₀ t).mp
  · linarith only [a,r]
  · linarith only [b,l]

theorem peak_other {n : ℕ} (u : n < 65536) (w : n ≠ 57478) :
    ∃ a : ℤ, |phase n-a| < cut := by
  have f := orbit_box u
  have h : scale n = 2^(82024-n-19)*2^19 := by
    unfold scale
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [h] at f
  exact slice_bound (Nat.pow_le_pow_right (by norm_num) (by omega)) f (unequal u w)

theorem peak_eq : |phase 57478-(center:ℝ)| = peak := by
  have h := peak_bounds.1
  unfold peak cut at h
  unfold peak
  rw [abs_of_nonpos (by linarith only [h])]
  ring

theorem peak_here (z : ℤ) : peak ≤ |phase 57478-z| := by
  have h := peak_bounds.2
  unfold peak at *
  rcases le_or_gt (center:ℤ) z with l|l
  · have r : (center:ℝ) ≤ z := by exact_mod_cast l
    apply le_trans _ (neg_le_abs _)
    linarith only [r]
  · have r : (z:ℝ)+1 ≤ center := by
      exact_mod_cast (show z+1 ≤ (center:ℤ) by omega)
    apply le_trans _ (le_abs_self _)
    linarith only [h,r]

end Parity251
#print axioms Parity251.peak_bounds
#print axioms Parity251.peak_other
#print axioms Parity251.peak_eq
#print axioms Parity251.peak_here
