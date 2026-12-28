import Remote

/-!
Test all starts of a run of identical bits at once. The union
contains every start with a one in its window. The intersection
contains precisely the starts of all-one windows.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

def anyAt (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => anyAt x j ||| (x >>> (j+1))

def allAt (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => allAt x j &&& (x >>> (j+1))

theorem any_false {x n k : ℕ} (f : ∀ j ≤ k, x.testBit (n+j)=false) :
    (anyAt x k).testBit n=false := by
  induction k with
  | zero => exact f 0 le_rfl
  | succ j ih =>
    rw [anyAt,Nat.testBit_or,Nat.testBit_shiftRight,add_comm (j+1) n,
      f _ le_rfl,ih (fun i h => f i (by omega))]
    rfl

theorem all_true {x n k : ℕ} (f : ∀ j ≤ k, x.testBit (n+j)=true) :
    (allAt x k).testBit n=true := by
  induction k with
  | zero => exact f 0 le_rfl
  | succ j ih =>
    rw [allAt,Nat.testBit_and,Nat.testBit_shiftRight,add_comm (j+1) n,
      f _ le_rfl,ih (fun i h => f i (by omega))]
    rfl

theorem not_constant {x n k : ℕ} (a : (anyAt x k).testBit n = true)
    (b : (allAt x k).testBit n = false) :
    0 < x/2^n % 2^(k+1) ∧ x/2^n % 2^(k+1) < 2^(k+1)-1 := by
  have h (j : ℕ) (r : j ≤ k) :
      (x/2^n % 2^(k+1)).testBit j = x.testBit (n+j) := by
    rw [Nat.testBit_mod_two_pow,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,
      decide_eq_true (by omega : j<k+1), Bool.true_and]
  constructor
  · by_contra! z
    have f : x/2^n % 2^(k+1)=0 := by omega
    have u : (anyAt x k).testBit n = false := by
      apply any_false
      intro j t
      rw [← h j t,f]
      simp
    simp [a] at u
  · by_contra! z
    have g := Nat.mod_lt (x/2^n) (by positivity : 0 < 2^(k+1))
    have f : x/2^n % 2^(k+1)=2^(k+1)-1 := by omega
    have u : (allAt x k).testBit n = true := by
      apply all_true
      intro j t
      rw [← h j t,f,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    simp [b] at u

end Parity251
#print axioms Parity251.any_false
#print axioms Parity251.all_true
#print axioms Parity251.not_constant
