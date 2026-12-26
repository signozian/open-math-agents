import PuncturedTest

/-!
Replace h+1 consecutive primes starting at i by a single value. There
is exactly one real value that rejoins the unmodified sequence.
The integer h denotes the reduction in length.
-/
noncomputable section
namespace Info251
open Remote251 Erase251 Finset

def collapse (i h : ℕ) := 2*T i - T (i+1+h)

def joined (i h : ℕ) (x : ℝ) : ℝ :=
  ((2:ℝ)*pre i + x + T (i+1+h))/2^(i+1)

theorem joined_exact (i h : ℕ) (x : ℝ) :
    (2:ℝ)^(i+1)*(joined i h x - classicalTotal) = x - collapse i h := by
  have e : T i + pre i = 2^i*classicalTotal := by
    rw [T,← classicalTotal_eq,sub_add_cancel]
  rw [joined,mul_sub,mul_div_cancel₀ _ (by positivity),collapse,pow_succ]
  linarith only [e]

theorem joined_iff (i h : ℕ) (x : ℝ) :
    joined i h x = classicalTotal ↔ x = collapse i h := by
  rw [← sub_eq_zero,← mul_eq_zero_iff_left (by positivity : (2:ℝ)^(i+1) ≠ 0),
    joined_exact,sub_eq_zero]

theorem collapse_steps (i h : ℕ) :
    collapse i h = p i - ∑ j ∈ range h, G (i+1+j) := by
  induction h with
  | zero => simp [collapse,orig]
  | succ h ih =>
    rw [sum_range_succ,← sub_sub,← ih,collapse,collapse,← Nat.add_assoc]
    linarith only [progress (i+1+h)]

theorem collapse_residue (i h : ℕ) :
    collapse i h = ((p i:ℤ) + horner (offsets (i+1) 0) h : ℤ) -
      ((2:ℝ)^h-1)*T (i+1) := by
  have a := window_exact (i+1) h 0
  simp only [Int.cast_zero,sub_zero] at a
  rw [collapse]
  push_cast
  linarith only [a,orig i]

theorem collapse_in_gap (i h : ℕ) (hp : 0 < h)
    (gap : ∑ j ∈ range h, G (i+1+j) < g (i-1)) (late : 0 < i) :
    (p (i-1):ℝ) < collapse i h ∧ collapse i h < p i := by
  have step : (g (i-1):ℝ) = (p i:ℝ) - p (i-1) := by
    rw [g,Nat.sub_add_cancel late,Nat.cast_sub (p_strictMono.monotone (by omega))]
  have pos : 0 < ∑ j ∈ range h, G (i+1+j) :=
    sum_pos (fun j _ => G_pos _) (nonempty_range_iff.mpr hp.ne')
  rw [collapse_steps]
  constructor <;> linarith only [pos,step,gap]

end Info251
#print axioms Info251.joined_exact
#print axioms Info251.joined_iff
#print axioms Info251.collapse_steps
#print axioms Info251.collapse_residue
#print axioms Info251.collapse_in_gap
