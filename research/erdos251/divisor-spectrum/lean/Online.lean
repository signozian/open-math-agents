import Subpower

/-!
The online expression tests y+1. Its pulse uses the count of primes up
to y and the most recent gaps. Its other factor uses only divisibility
of y+1. The equality with the sum by ranks also fixes the endpoints.
-/

noncomputable section
namespace Spectrum251
open Finset Remote251 Response251

def previous (y : ℕ) := Nat.primeCounting y - 1

def readLimit (e k d : ℕ) := 2*residue (e-k) k d / d

def before (a k d y : ℕ) :=
  pulse a (readLimit (previous y) k d) (y - p (previous y)+1)

def fromIntegers (j a m : ℕ) :=
  (∑ y ∈ Ico (p (2^j)) (p (2^j+2^j)),
    before a (precision j m) (Boundary251.multiplier j) y * test (2^(8*a)) (y+1)) / (2:ℝ)^j

theorem deadline_formula (e k d : ℕ) : deadline e k d = readLimit e k d := by
  rw [deadline,Predictor251.earlier,back,readLimit]
  push_cast
  rw [mul_one,← mul_div_assoc,← Nat.cast_ofNat (n:=2),← Nat.cast_mul,Nat.floor_div_eq_div]

theorem previous_eq (e y : ℕ) (lo : p e ≤ y) (hi : y < p (e+1)) :
    previous y = e := by
  have a := Nat.monotone_primeCounting lo
  have b := Nat.monotone_primeCounting' (show y+1 ≤ p (e+1) from hi)
  unfold p at a
  rw [Prior.pi_nth] at a
  change Nat.primeCounting y ≤ Nat.primeCounting' (Nat.nth Nat.Prime (e+1)) at b
  rw [Nat.primeCounting'_nth_eq] at b
  unfold previous
  omega

theorem observed_online (a e k d : ℕ) :
    observed a e k d =
      ∑ y ∈ Ico (p e) (p (e+1)), before a k d y * test (2^(8*a)) (y+1) := by
  rw [observed,Finset.sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  have lo : p e ≤ p e+i := by omega
  have small : i < p (e+1)-p e := mem_range.mp hi
  have up : p e+i < p (e+1) := by omega
  rw [before,previous_eq e _ lo up,Nat.add_sub_cancel_left,deadline_formula,Nat.add_assoc]

theorem block_online (a s l k d : ℕ) :
    block a s l k d =
      ∑ y ∈ Ico (p s) (p (s+l)), before a k d y * test (2^(8*a)) (y+1) := by
  induction l with
  | zero => simp [block]
  | succ l ih =>
    rw [block,sum_range_succ,← block,ih,observed_online,Nat.add_assoc s l 1]
    exact Finset.sum_Ico_consecutive _
      (p_strictMono.monotone (by omega))
      (p_strictMono.monotone (by omega))

theorem integer_formula (j a m : ℕ) : statistic j a m = fromIntegers j a m := by
  rw [statistic,fromIntegers,block_online]

theorem online_pinned (gain : ∃ r : ℕ, 0 < r ∧ ∀ B : ℕ, ∃ j ≥ B,
    fromIntegers j (lengthScale j) (extension j) ≤ 1/(2:ℝ)^(j.log2/r)) :
    type_of% @Erdos251.erdos_251 := by
  apply subpower_pinned
  simpa only [Cancellation,value,integer_formula] using gain

#print axioms Spectrum251.deadline_formula
#print axioms Spectrum251.previous_eq
#print axioms Spectrum251.integer_formula
#print axioms Spectrum251.online_pinned
end Spectrum251
