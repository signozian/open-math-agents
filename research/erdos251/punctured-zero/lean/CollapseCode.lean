import OddTail

/-!
A finite arithmetic test for replacing h+1 primes at rank i by one
integer z. Exactly 2i original primes follow the replacement.
-/
noncomputable section
namespace Info251
open Remote251 Zero251

def code (i h : ℕ) (z : ℤ) : ℤ :=
  2^(2*i)*(2*(pre i:ℤ)+z) + horner (offsets (i+1+h) 0) (2*i)

def Pass (i h d : ℕ) (z : ℤ) : Prop :=
  ∃ w : ℤ, |(d:ℤ)*code i h z - 2^(i+1+2*i)*w| ≤ (d:ℤ)*cap (3*i)

def Grid (d : ℕ) : Prop := ∃ w : ℤ, (d:ℝ)*classicalTotal = w

variable {i h d : ℕ} {z : ℤ}

theorem code_exact (i h : ℕ) (z : ℤ) :
    (2:ℝ)^(i+1+2*i)*joined i h z = (code i h z:ℝ) + T (i+1+h+2*i) := by
  have e := window_exact (i+1+h) (2*i) 0
  simp only [Int.cast_zero,sub_zero] at e
  rw [joined,pow_add, mul_comm ((2:ℝ)^(i+1)),mul_assoc,mul_div_cancel₀ _ (by positivity),code]
  push_cast
  linarith only [e]

theorem tail_cap (p : 0 < i) (r : h ≤ i) :
    |T (i+1+h+2*i)| ≤ cap (3*i) := by
  rw [abs_of_nonneg (tail_height _).1]
  apply le_trans (tail_height _).2
  unfold cap
  push_cast
  gcongr
  linarith only [show (h:ℝ) ≤ i by exact_mod_cast r,
    show (1:ℝ) ≤ i by exact_mod_cast p]

theorem exact_pass (p : 0 < i) (r : h ≤ i)
    (eq : joined i h z = classicalTotal) (grid : Grid d) : Pass i h d z := by
  obtain ⟨w,hw⟩ := grid
  refine ⟨w,?_⟩
  have e : (d:ℝ)*code i h z - 2^(i+1+2*i)*w = -(d*T (i+1+h+2*i)) := by
    rw [← hw,← eq]
    linear_combination -(d:ℝ) * code_exact i h z
  have b := mul_le_mul_of_nonneg_left (tail_cap p r) (Nat.cast_nonneg (α:=ℝ) d)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),← abs_mul,← abs_neg,← e,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)] at b
  exact_mod_cast b

theorem pass_close (p : 0 < i) (r : h ≤ i) (test : Pass i h d z) :
    ∃ w : ℤ, |(2:ℝ)^(i+1+2*i)*(d*joined i h z - w)| ≤ 2*d*cap (3*i) := by
  obtain ⟨w,hw⟩ := test
  have k : |(d:ℝ)*code i h z - 2^(i+1+2*i)*w| ≤ d*(cap (3*i):ℝ) := by
    exact_mod_cast hw
  have e := abs_le.mp k
  have b := abs_le.mp (tail_cap p r)
  have l := mul_le_mul_of_nonneg_left b.1 (Nat.cast_nonneg (α:=ℝ) d)
  have u := mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg (α:=ℝ) d)
  refine ⟨w,abs_le.mpr ?_⟩
  have y := congrArg (fun x : ℝ => d*x) (code_exact i h z)
  constructor <;> linarith only [l,u,e.1,e.2,y]

end Info251
#print axioms Info251.code_exact
#print axioms Info251.exact_pass
#print axioms Info251.pass_close
