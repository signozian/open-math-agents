import WideRead

/-!
A signed representative is defined by subtracting an integer
multiple of the radix. Its first difference against doubling the
previous representative has a single integer carry.
-/
noncomputable section
namespace Carry251
open Remote251

def remainder (Q m i : ℕ) : ℤ :=
  2*(digits Q m i:ℤ)-radix Q*(symbol Q m i:ℤ)

def score (Q m i : ℕ) := remainder Q m (i+1)-2*remainder Q m i

def carry (Q m i : ℕ) : ℤ :=
  2*(m:ℤ)*g i+symbol Q m (i+1)-2*(symbol Q m i:ℤ)

def target (Q m j : ℕ) : ℤ := 2*(m:ℤ)*g (j+size Q)

theorem remainder_bound (Q m i : ℕ) :
    -(radix Q:ℤ) ≤ 2*remainder Q m i ∧ 2*remainder Q m i ≤ radix Q := by
  let u := digits Q m i
  let v := radix Q
  have w := read_margin u v (radix_pos Q)
  have vp : 0 < (v:ℝ) := by exact_mod_cast radix_pos Q
  have k : |2*(u:ℝ)-v*read u v| ≤ 1/2*v := by
    have r := mul_le_mul_of_nonneg_right w vp.le
    rw [← abs_of_pos vp,← abs_mul] at r
    rw [abs_of_pos vp,sub_mul,mul_assoc 2,div_mul_cancel₀ _ vp.ne',mul_comm (read u v:ℝ)] at r
    exact r
  have double : -(v:ℝ) ≤ 2*(2*(u:ℝ)-v*read u v) ∧
      2*(2*(u:ℝ)-v*read u v) ≤ v := by
    constructor <;> linarith only [abs_le.mp k]
  unfold remainder symbol
  exact_mod_cast double

theorem word_step (i k : ℕ) :
    (word (i+1) k:ℤ) = 2*word i k+g (i+k)-2^k*(g i:ℤ) := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word,word,show i+1+k=i+(k+1) by omega,pow_succ]
    push_cast
    rw [ih]
    ring

theorem score_eq (Q m i : ℕ) :
    score Q m i=target Q m i-radix Q*carry Q m i := by
  unfold score remainder carry target digits radix
  push_cast
  rw [word_step]
  ring

theorem score_bound (Q m i : ℕ) :
    -(3*(radix Q:ℤ)) ≤ 2*score Q m i ∧ 2*score Q m i ≤ 3*(radix Q:ℤ) := by
  have x := remainder_bound Q m i
  have y := remainder_bound Q m (i+1)
  unfold score
  omega

end Carry251
#print axioms Carry251.remainder_bound
#print axioms Carry251.word_step
#print axioms Carry251.score_eq
#print axioms Carry251.score_bound
