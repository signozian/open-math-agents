import PeakBits
import ExactZero

/-!
At the pinned rank n the stored numerator has scaling 2^(82024−n).
A missing interior pattern gives an explicit one-step distance bound.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Principal251 Remote251

def scale (n : ℕ) := 2^(82024-n)

def phase (n : ℕ) := 2^n*total

def cut : ℝ := 4999989/10000000

set_option exponentiation.threshold 262144

theorem orbit_box {n : ℕ} (u : n < 65536) :
    Box (phase n) literal (2^38) (scale n) := by
  have a := precise_box
  have b : (scale n:ℝ)*phase n=((2^82025:ℕ):ℝ)*classicalTotal := by
    rw [phase,scale,classicalTotal_eq]
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega),pow_succ (2:ℝ) 82024,
      mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨by unfold scale;positivity,b.symm ▸ a.2.1,b.symm ▸ a.2.2⟩

theorem half_strip {y : ℝ} {a : ℕ}
    (l : a+1/262144 ≤ 2*y) (r : 2*y ≤ a+1-1/300000) :
    ∃ z : ℤ, |y-z| < cut := by
  have t : (a:ℤ)=2*((a:ℤ)/2) ∨ (a:ℤ)=2*((a:ℤ)/2)+1 := by omega
  unfold cut
  rcases t with h|h
  · have k : (a:ℝ)=2*(((a:ℤ)/2:ℤ):ℝ) := by exact_mod_cast h
    exact ⟨(a:ℤ)/2,abs_lt.mpr ⟨by linarith only [l,k],by linarith only [r,k]⟩⟩
  · have k : (a:ℝ)=2*(((a:ℤ)/2:ℤ):ℝ)+1 := by exact_mod_cast h
    refine ⟨(a:ℤ)/2+1,?_⟩
    rw [Int.cast_add,Int.cast_one]
    exact abs_lt.mpr ⟨by linarith only [l,k],by linarith only [r,k]⟩

theorem slice_bound {y : ℝ} {w m : ℕ} (p : 2^60 ≤ m)
    (f : Box y w (2^38) (m * 2^19))
    (g : 0 < w/m % 2^18 ∧ w/m % 2^18 < 2^18-1) :
    ∃ z : ℤ, |y-z| < cut := by
  have z : 0 < m := by omega
  let a := w/m/2^18
  have v := Nat.mod_add_div (w/m) (2^18)
  have l := Nat.div_mul_le_self w m
  have h := Nat.lt_mul_div_succ w z
  have lo : (2^18*a+1)*m ≤ w :=
    (Nat.mul_le_mul_right m (show 2^18*a+1 ≤ w/m by unfold a;omega)).trans l
  have hi : w < m*(2^18*a+2^18-1) :=
    h.trans_le (Nat.mul_le_mul_left m (by unfold a;omega))
  obtain ⟨_,b,c⟩ := f
  have lm : ((2:ℝ)^18*a+1)*m ≤ w := by exact_mod_cast lo
  have um : (w:ℝ) < m*((2:ℝ)^18*a+2^18-1) := by
    have u := (Nat.cast_lt (α:=ℝ)).mpr hi
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2^18*a+2^18)] at u
    push_cast at u
    norm_num at u ⊢
    exact u
  have pm : (2:ℝ)^60 ≤ m := by exact_mod_cast p
  have t : (0:ℝ) < m := by exact_mod_cast z
  push_cast at b c
  apply half_strip (a:=a)
  · apply (mul_le_mul_iff_right₀ t).mp
    linarith only [lm,b]
  · apply (mul_le_mul_iff_right₀ t).mp
    linarith only [um,b,c,pm]

end Parity251
#print axioms Parity251.orbit_box
#print axioms Parity251.half_strip
#print axioms Parity251.slice_bound
