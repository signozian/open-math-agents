import EveryArc

/-!
Take a closed arc whose endpoints are two orbit points. Reflection
uses oddness of the summands and includes the point at zero.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def phase (x : ℝ) (n : ℕ) := -((n:ℝ)+1)*x

theorem phase_left (x : ℝ) (n : ℕ) : pulse x (phase x n) n = -pulse x 0 n := by
  unfold pulse
  rw [← sum_range_reflect (fun i => 8*saw (point x (phase x n) (i+1))),← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  have e : point x (phase x n) (n-1-i+1) = -point x 0 (i+1) := by
    unfold point phase
    rw [Nat.cast_add,Nat.cast_sub (by omega : i ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [e,saw_neg,mul_neg]

theorem phase_pulse (x : ℝ) (m n : ℕ) :
    pulse x (phase x n) (m+n+1) = pulse x 0 m-pulse x 0 n := by
  have d : pulse x (phase x n) (n+1) = -pulse x 0 n := by
    rw [pulse_add,phase_left,show point x (phase x n) (n+1) = 0 by
        unfold point phase;push_cast;ring,saw_zero,mul_zero,add_zero]
  have e (i : ℕ) : point x (phase x n) (n+1+i+1) = point x 0 (i+1) := by
    unfold point phase
    push_cast
    ring
  have s : pulse x (phase x n) (m+n+1) =
      pulse x (phase x n) (n+1)+pulse x 0 m := by
    rw [show m+n+1=n+1+m by omega,pulse,sum_range_add]
    simp only [e,pulse]
  rw [s,d]
  ring

theorem pulse_shift (x t : ℝ) (z : ℤ) (n : ℕ) :
    pulse x (t-z) n = pulse x t n := by
  unfold pulse
  apply sum_congr rfl
  intro i _
  rw [show point x (t-z) (i+1)=point x t (i+1)-z by unfold point;ring,saw_sub]

theorem chosen_arc (x u v : ℝ) (M : ℕ) :
    ∃ t r : ℝ, 0 ≤ r ∧ r ≤ 1/2 ∧
      pulse x u M - pulse x v M ≤ 8*((tally x t r M:ℝ)-2*r*M) := by
  let r := Int.fract (v-u)/2
  have l : 0 ≤ r := div_nonneg (Int.fract_nonneg _) (by norm_num)
  have k : r ≤ 1/2 := div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by norm_num)
  have f : u+r+r = v-⌊v-u⌋ := by
    unfold r
    linarith only [Int.fract_add_floor (v-u)]
  have e := smooth_total x (u+r) r M
  rw [add_sub_cancel_right,f,pulse_shift] at e
  exact ⟨u+r,r,l,k,by linarith only [e,smooth_lower (a:=x) (t:=u+r) (M:=M) l k]⟩

end Principal251
#print axioms Principal251.phase_left
#print axioms Principal251.phase_pulse
#print axioms Principal251.pulse_shift
#print axioms Principal251.chosen_arc
