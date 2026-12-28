import WaitingBound
import CriticalPeak26

/-!
A second scan up to the first maximizing position isolates the
largest value on the earlier part of the unit-height path.
-/
noncomputable section
namespace Parity251
open Principal251

def innerWord := literal / 2^24530

set_option exponentiation.threshold 262144
set_option maxHeartbeats 1200000
theorem scanInner :
    ((anyAt innerWord 15 % 2^57478) ||| 2^22803) = 2^57478-1 ∧
    allAt innerWord 15 % 2^57478=0 := by
  decide +kernel

theorem inner_unequal {n : ℕ} (u : n < 57478) (v : n ≠ 34674) :
    0 < literal/2^(82024-n-17) % 2^16 ∧
      literal/2^(82024-n-17) % 2^16 < 2^16-1 := by
  let j := 57477-n
  have a : j < 57478 := by unfold j;omega
  have b : 22803 ≠ j := by unfold j;omega
  have t := congrArg (fun w : ℕ => w.testBit j) scanInner.1
  have s := congrArg (fun w : ℕ => w.testBit j) scanInner.2
  simp only [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_two_pow,
    Nat.testBit_two_pow_sub_one,decide_eq_true a,decide_eq_false b,Bool.or_false,
    Bool.true_and] at t
  simp at s
  have k := not_constant t s
  unfold innerWord at k
  rw [Nat.div_div_eq_div_mul,← pow_add,show 24530+j=82024-n-17 by unfold j;omega] at k
  exact k

theorem quarter_strip {y : ℝ} {a : ℕ}
    (l : a+1/65536 ≤ 2*y) (r : 2*y ≤ a+1-1/70000) :
    ∃ z : ℤ, |y-z| < smallCut := by
  have t : (a:ℤ)=2*((a:ℤ)/2) ∨ (a:ℤ)=2*((a:ℤ)/2)+1 := by omega
  unfold smallCut
  rcases t with h|h
  · have k : (a:ℝ)=2*(((a:ℤ)/2:ℤ):ℝ) := by exact_mod_cast h
    exact ⟨(a:ℤ)/2,abs_lt.mpr ⟨by linarith only [l,k],by linarith only [r,k]⟩⟩
  · have k : (a:ℝ)=2*(((a:ℤ)/2:ℤ):ℝ)+1 := by exact_mod_cast h
    refine ⟨(a:ℤ)/2+1,?_⟩
    rw [Int.cast_add,Int.cast_one]
    exact abs_lt.mpr ⟨by linarith only [l,k],by linarith only [r,k]⟩

theorem inner_bound {y : ℝ} {w m : ℕ} (p : 2^60 ≤ m)
    (f : Box y w (2^38) (m * 2^17))
    (g : 0 < w/m % 2^16 ∧ w/m % 2^16 < 2^16-1) :
    ∃ z : ℤ, |y-z| < smallCut := by
  have z : 0 < m := by omega
  let a := w/m/2^16
  have v := Nat.mod_add_div (w/m) (2^16)
  have l := Nat.div_mul_le_self w m
  have h := Nat.lt_mul_div_succ w z
  have lo : (2^16*a+1)*m ≤ w :=
    (Nat.mul_le_mul_right m (show 2^16*a+1 ≤ w/m by unfold a;omega)).trans l
  have hi : w < m*(2^16*a+2^16-1) :=
    h.trans_le (Nat.mul_le_mul_left m (by unfold a;omega))
  obtain ⟨_,b,c⟩ := f
  have lm : ((2:ℝ)^16*a+1)*m ≤ w := by exact_mod_cast lo
  have um : (w:ℝ) < m*((2:ℝ)^16*a+2^16-1) := by
    have u := (Nat.cast_lt (α:=ℝ)).mpr hi
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2^16*a+2^16)] at u
    push_cast at u
    norm_num at u ⊢
    exact u
  have pm : (2:ℝ)^60 ≤ m := by exact_mod_cast p
  have t : (0:ℝ) < m := by exact_mod_cast z
  push_cast at b c
  apply quarter_strip (a:=a)
  · apply (mul_le_mul_iff_right₀ t).mp
    linarith only [lm,b]
  · apply (mul_le_mul_iff_right₀ t).mp
    linarith only [um,b,c,pm]


def innerCenter := literal / scale 34674+1

def innerPeak := (innerCenter:ℝ)-phase 34674

set_option exponentiation.threshold 262144
set_option maxHeartbeats 2400000

theorem innerPeak_bounds : smallCut < innerPeak ∧ innerPeak < 1/2 := by
  have f : 499994*scale 34674 + 1000000*(literal+2^38) <
      1000000*(innerCenter*scale 34674) ∧
      2*(innerCenter*scale 34674) < 2*literal+scale 34674 := by decide +kernel
  obtain ⟨h,l,r⟩ := orbit_box (n:=34674) (by decide)
  have a : 499994*(scale 34674:ℝ) + 1000000*(literal+(2:ℝ)^38) <
      1000000*(innerCenter*(scale 34674:ℝ)) := by exact_mod_cast f.1
  have b : 2*(innerCenter*(scale 34674:ℝ)) < 2*literal+(scale 34674:ℝ) := by
    exact_mod_cast f.2
  rw [Nat.cast_pow,Nat.cast_ofNat] at r
  have t : (0:ℝ)<scale 34674 := by exact_mod_cast h
  unfold smallCut innerPeak
  constructor <;> apply (mul_lt_mul_iff_right₀ t).mp
  · linarith only [a,r]
  · linarith only [b,l]

theorem innerPeak_other {n : ℕ} (u : n < 57478) (w : n ≠ 34674) :
    ∃ a : ℤ, |phase n-a| < smallCut := by
  have f := orbit_box (n:=n) (by omega)
  have h : scale n = 2^(82024-n-17)*2^17 := by
    unfold scale
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [h] at f
  exact inner_bound (Nat.pow_le_pow_right (by norm_num) (by omega)) f (inner_unequal u w)

theorem innerPeak_eq : |phase 34674-(innerCenter:ℝ)| = innerPeak := by
  have h := innerPeak_bounds.1
  unfold innerPeak smallCut at h
  unfold innerPeak
  rw [abs_of_nonpos (by linarith only [h])]
  ring

theorem innerPeak_here (z : ℤ) : innerPeak ≤ |phase 34674-z| := by
  have h := innerPeak_bounds.2
  unfold innerPeak at *
  rcases le_or_gt (innerCenter:ℤ) z with l|l
  · have r : (innerCenter:ℝ) ≤ z := by exact_mod_cast l
    apply le_trans _ (neg_le_abs _)
    linarith only [r]
  · have r : (z:ℝ)+1 ≤ innerCenter := by
      exact_mod_cast (show z+1 ≤ (innerCenter:ℤ) by omega)
    apply le_trans _ (le_abs_self _)
    linarith only [h,r]

end Parity251
#print axioms Parity251.scanInner
#print axioms Parity251.inner_unequal
#print axioms Parity251.quarter_strip
#print axioms Parity251.inner_bound
#print axioms Parity251.innerPeak_bounds
#print axioms Parity251.innerPeak_other
#print axioms Parity251.innerPeak_eq
#print axioms Parity251.innerPeak_here
