import SuffixBudget

/-!
Compute a lower bound for the clipped price from twelve successive
gaps. The actual terminal height may be larger than that lower bound.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def units : ℕ := 1048576

def gapWord (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2*gapWord i j + g (i+j)

def Stamp (i c : ℕ) : Prop :=
  16*c ≤ units ∧ c*(2^12*g i+gapWord (i+1) 12) ≤ units*gapWord (i+1) 12

variable {i j n c : ℕ}

theorem gap_expansion (y : ℝ) (i j : ℕ) :
    (gapWord i j:ℝ)+base y (i+j) = 2^j*base y i := by
  induction j with
  | zero => simp [gapWord]
  | succ j ih =>
    rw [gapWord,← Nat.add_assoc,base_step,pow_succ]
    push_cast
    linarith only [ih]

theorem lower_fee (hn : 32 ≤ n) (l : i+13 ≤ n) (p : Stamp i c) :
    (c:ℝ) ≤ units*fee (ratio (refSum n) i) := by
  let y := refSum n
  have a : 0 < base y i := prefix_pos hn (by omega)
  have b : (gapWord (i+1) 12:ℝ) ≤ 2^12*base y (i+1) := by
    rw [← gap_expansion]
    exact le_add_of_nonneg_right (prefix_pos hn l).le
  have v : 16*(c:ℝ) ≤ units := by exact_mod_cast p.1
  have z : (c:ℝ)*(2^12*g i+(gapWord (i+1) 12:ℝ)) ≤
      (units:ℝ)*gapWord (i+1) 12 := by exact_mod_cast p.2
  have w : (0:ℝ) ≤ (units:ℝ)-c := by linarith only [v,Nat.cast_nonneg (α:=ℝ) c]
  have k := mul_le_mul_of_nonneg_left b w
  have t := base_step y i
  rw [fee,mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply le_min
  · change (c:ℝ) ≤ (units:ℝ)*(base y (i+1)/(2*base y i))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [z,k,congrArg (fun r : ℝ => (c:ℝ)*r) t]
  · linarith only [v]

end Average251
#print axioms Average251.gap_expansion
#print axioms Average251.lower_fee
