import InitialPulse
import ChordTotals

/-!
Uniform control on closed arcs follows by increasing the radius
by one sixteenth of the inverse length. The margin in the pulse
bound pays for this change even at a singleton arc.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def Accurate (D : ℕ) (x : ℝ) (M : ℕ) : Prop :=
  ∀ t r : ℝ, 0 ≤ r → r ≤ 1/2 →
    |(tally x t r M:ℝ)-2*r*M| < allowance D M

variable {D C a w i M : ℕ} {x : ℝ} {V : Basis}

theorem smooth_error (b : ∀ t : ℝ, |pulse x t M|+1 ≤ 4*(allowance D M:ℝ))
    (t r : ℝ) : |smoothed x t r M-2*r*M| + 1/4 ≤ allowance D M := by
  have s := abs_sub (pulse x (t-r) M) (pulse x (t+r) M)
  rw [← smooth_total,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)] at s
  linarith only [s,b (t-r),b (t+r)]

theorem pulse_accurate (l : 0 < M)
    (b : ∀ t : ℝ, |pulse x t M|+1 ≤ 4*(allowance D M:ℝ)) : Accurate D x M := by
  intro t r p q
  rw [abs_lt]
  constructor
  · have h := smooth_error b t r
    linarith only [h,neg_le_abs (smoothed x t r M-2*r*M),smooth_lower
      (a:=x) (M:=M) (t:=t) p q]
  let e := 1/(16*(M:ℝ))
  have y : (0:ℝ) < M := Nat.cast_pos.mpr l
  have z : e*M=1/16 := by unfold e;field_simp
  have g : r < r+e := lt_add_of_pos_right _ (by unfold e;positivity)
  rcases le_total (r+e) (1/2) with h|h
  · have a := smooth_error b t (r+e)
    linarith only [a,le_abs_self (smoothed x t (r+e) M-2*(r+e)*M),
      smooth_upper (a:=x) (M:=M) (t:=t) p g h,z]
  have f := mul_le_mul_of_nonneg_right h y.le
  linarith only [f,z,tally_trivial x t r M,b t,abs_nonneg (pulse x t M)]

theorem Run.accurate (h : Run C D (startBasis a) V 0 w i)
    (g : Straddle x V.1 V.2) (l : 0 < M) (s : M < V.2.2) :
    Accurate D x M := pulse_accurate l (h.pulse_limit g l s)

theorem Accurate.translated (h : Accurate D x M) (start : ℤ) (v r : ℝ)
    (p : 0 ≤ r) (q : r ≤ 1/2) :
    |(((range M).filter (fun i : ℕ =>
      ∃ z : ℤ, |((start:ℝ)+i)*x-v-z| ≤ r)).card:ℝ)-2*r*M| < allowance D M := by
  have e (i : ℕ) : ((start:ℝ)+i)*x-v = point x (start*x-v-x) (i+1) := by
    unfold point
    push_cast
    ring
  have f : (range M).filter (fun i : ℕ => ∃ z : ℤ, |((start:ℝ)+i)*x-v-z| ≤ r) =
      (range M).filter (fun i : ℕ => inside (point x (start*x-v-x) (i+1)) r) := by
    ext i
    rw [mem_filter,mem_filter,e]
    rfl
  rw [f]
  exact h (start*x-v-x) r p q

end Principal251
#print axioms Principal251.smooth_error
#print axioms Principal251.pulse_accurate
#print axioms Principal251.Run.accurate
#print axioms Principal251.Accurate.translated
