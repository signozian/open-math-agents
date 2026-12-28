import SignedException
import LaterPositions

/-!
Two exceptional scales either separate by a fixed ratio or force
the terminal height to double. The product of a cubic and the
terminal height therefore doubles in both cases.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def potential (t : ℕ) : ℝ := (t:ℝ)^3*T (2*(251*t))

variable {t u : ℕ}

theorem near_growth (h : 0 < t) (l : t < u) (r : 5*u ≤ 7*t)
    (a : exceptional t) (b : exceptional u) :
    2*T (2*(251*t)) ≤ T (2*(251*u)) := by
  obtain ⟨_,y,x,c,_⟩ := a
  obtain ⟨_,z,v,_,d⟩ := b
  rw [← x.later h l.le r v] at d
  have e : 0 ≤ classicalTotal-y := by
    have p : 0 < scaleError (251*t) y := by linarith only [c,tail_two (2*(251*t))]
    exact nonneg_of_mul_nonneg_right p.le (by positivity : (0:ℝ)<2^(2*(251*t)))
  have k : (16:ℝ)*2^(2*(251*t)) ≤ 2^(2*(251*u)) := by
    rw [show (16:ℝ)=2^4 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have w := mul_le_mul_of_nonneg_right k e
  unfold scaleError at c d
  linarith only [c,d,w]

theorem potential_double (h : 0 < t) (l : t < u)
    (a : exceptional t) (b : exceptional u) :
    2*potential t ≤ potential u := by
  unfold potential
  have e : t ≤ u := l.le
  by_cases r : 5*u ≤ 7*t
  · rw [mul_left_comm]
    exact mul_le_mul (by gcongr) (near_growth h l r a b)
      (mul_nonneg (by norm_num) (tail_height _).1) (by positivity)
  have p : (7:ℝ)*t ≤ 5*u := by exact_mod_cast (show 7*t ≤ 5*u by omega)
  have z := pow_le_pow_left₀ (by positivity) p 3
  have v : 2*(t:ℝ)^3 ≤ (u:ℝ)^3 := by linarith only [z,show 0 ≤ (t:ℝ)^3 by positivity]
  rw [← mul_assoc]
  exact mul_le_mul v (tail_order (by omega)) (tail_height _).1 (by positivity)

theorem potential_lower (h : 0 < t) : 2 ≤ potential t := by
  have v : (1:ℝ) ≤ t := by exact_mod_cast h
  exact (tail_two _).trans (le_mul_of_one_le_left (tail_height _).1 (one_le_pow₀ v))

theorem potential_upper (h : t ≤ u) :
    potential t ≤ (((u+1)^3*cap (251*u):ℕ):ℝ) := by
  unfold potential
  push_cast
  exact mul_le_mul (by gcongr;linarith only [show (t:ℝ) ≤ u by exact_mod_cast h])
    ((tail_order (by omega : 2*(251*t) ≤ 2*(251*u))).trans (cap_upper _))
    (tail_height _).1 (by positivity)

end Interval251
#print axioms Interval251.near_growth
#print axioms Interval251.potential_double
#print axioms Interval251.potential_lower
#print axioms Interval251.potential_upper
