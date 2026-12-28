import SparseRanges

/-!
An explicitly placed interval of length at least 2^(250t) fits
inside the critical range. All endpoints use only finite data.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def start (t : ℕ) : ℕ :=
  ⌈(2:ℝ)^(251*t)/(12*reference (2*(251*t)))⌉₊

def stopAt (t : ℕ) := start t + 2^(250*t)

variable {t m : ℕ}

theorem wide_growth (h : 64 ≤ t) : 128*cap (251*t) ≤ 2^t := by
  induction t,h using Nat.le_induction with
  | base => norm_num [cap]
  | succ t ht ih =>
    rw [pow_succ]
    unfold cap at *
    nlinarith only [ih,ht,Nat.mul_le_mul ht (le_refl t)]

theorem band_endpoints (h : 64 ≤ t) :
    (2:ℝ)^(251*t) ≤ 12*start t*reference (2*(251*t)) ∧
      9*stopAt t*reference (2*(251*t)) ≤ (2:ℝ)^(251*t) := by
  let W := reference (2*(251*t))
  have p : (0:ℝ) < W := lt_of_lt_of_le (by norm_num) (finite_one h)
  have a : (2:ℝ)^(251*t)/(12*W) ≤ start t := Nat.le_ceil _
  have b : (start t:ℝ) < (2:ℝ)^(251*t)/(12*W)+1 := Nat.ceil_lt_add_one (by positivity)
  have c := (div_le_iff₀ (by positivity : (0:ℝ)<12*W)).mp a
  have d := (lt_div_iff₀ (by positivity : (0:ℝ)<12*W)).mp (sub_lt_iff_lt_add.mpr b)
  have v : 128*W ≤ (2:ℝ)^t := (mul_le_mul_of_nonneg_left
    ((finite_below (2*(251*t))).trans (cap_upper _)) (by norm_num : (0:ℝ) ≤ 128)).trans
      (by exact_mod_cast wide_growth h)
  have x := mul_le_mul_of_nonneg_right v (by positivity : (0:ℝ) ≤ 2^(250*t))
  rw [← pow_add,show t+250*t=251*t by omega] at x
  have y := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=250*t)) p.le
  change (2:ℝ)^(251*t) ≤ 12*start t*W ∧ 9*stopAt t*W ≤ (2:ℝ)^(251*t)
  rw [stopAt,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  constructor <;> linarith only [c,d,x,y,p]

theorem in_band (h : 64 ≤ t) (a : start t ≤ m) (b : m ≤ stopAt t) :
    atBand (251*t) m := by
  have w : 0 ≤ reference (2*(251*t)) := (by norm_num : (0:ℝ) ≤ 1).trans (finite_one h)
  obtain ⟨l,r⟩ := band_endpoints h
  constructor
  · apply le_trans _ r
    gcongr
  · apply l.trans
    gcongr

theorem ordered (t : ℕ) : start t ≤ stopAt t := Nat.le_add_right _ _

theorem edited_bound (h : 64 ≤ t) (g : ¬exceptional t) :
    (edited (251*t) (start t) (stopAt t)).card ≤ allowance t :=
  sparse_band h g (in_band h le_rfl (ordered t)) (in_band h (ordered t) le_rfl) (ordered t)

end Interval251
#print axioms Interval251.wide_growth
#print axioms Interval251.band_endpoints
#print axioms Interval251.in_band
#print axioms Interval251.ordered
#print axioms Interval251.edited_bound
