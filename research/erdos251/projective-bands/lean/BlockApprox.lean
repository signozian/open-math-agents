import RationalPermutation

/-!
Compare a rational orbit to the true one after centering the
slope error at the midpoint of the block. The error is strictly
less than half of one grid spacing.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def shiftedCenter (x y : ℝ) (z : ℚ) := y + ((z.den:ℝ)-1)/2*(x-z)

variable {x y r t : ℝ} {z : ℚ} {i : ℤ}

theorem centered_shift (p : (z.den:ℝ)^2*|x-(z:ℝ)| ≤ 1) (v : i ∈ around z) (y : ℝ) :
    2*(z.den:ℝ)*|i*(z:ℝ)+shiftedCenter x y z-(i*x+y)| < 1 := by
  obtain ⟨a,b⟩ := mem_Ico.mp v
  have l : (0:ℝ) ≤ i := by exact_mod_cast a
  have u : (i:ℝ)+1 ≤ z.den := by exact_mod_cast (show i+1 ≤ (z.den:ℤ) by omega)
  have ab : 2*|((z.den:ℝ)-1)/2-i| < z.den := by
    have k : |((z.den:ℝ)-1)/2-i| < z.den/(2:ℝ) := by
      rw [abs_lt]
      constructor <;> linarith only [l,u]
    linarith only [k]
  have h := z.den_pos
  rw [shiftedCenter,show (i:ℝ)*z+(y+((z.den:ℝ)-1)/2*(x-z))-(i*x+y)=
    (((z.den:ℝ)-1)/2-i)*(x-z) by ring,abs_mul]
  by_cases e : x=(z:ℝ)
  · simp [e]
  have c := mul_lt_mul_of_pos_right ab (mul_pos (Nat.cast_pos.mpr h)
    (abs_pos.mpr (sub_ne_zero.mpr e)))
  linarith only [p,c]

theorem larger_arc {a b R : ℝ} (p : 0 < t) (h : t*|b-a| < 1)
    (u : t*r+1 ≤ t*R) (e : closedArc a r) : arc b R := by
  obtain ⟨k,w⟩ := e
  have d := (lt_div_iff₀' p).mpr h
  have v : r+1/t ≤ R := by
    apply le_of_mul_le_mul_left _ p
    rw [mul_add,mul_one_div_cancel p.ne']
    exact u
  refine ⟨k,?_⟩
  constructor <;> linarith only [(abs_le.mp w).1,(abs_le.mp w).2,
    (abs_lt.mp d).1,(abs_lt.mp d).2,v]

theorem smaller_arc {a b R : ℝ} (p : 0 < t) (h : t*|b-a| < 1)
    (u : t*R ≤ t*r-1) (e : arc b R) : closedArc a r := by
  obtain ⟨k,l,w⟩ := e
  have d := (lt_div_iff₀' p).mpr h
  have v : R+1/t ≤ r := by
    apply le_of_mul_le_mul_left _ p
    rw [mul_add,mul_one_div_cancel p.ne']
    linarith only [u]
  refine ⟨k,abs_le.mpr ?_⟩
  constructor <;> linarith only [l,w,(abs_lt.mp d).1,(abs_lt.mp d).2,v]

end Projective251
#print axioms Projective251.centered_shift
#print axioms Projective251.larger_arc
#print axioms Projective251.smaller_arc
