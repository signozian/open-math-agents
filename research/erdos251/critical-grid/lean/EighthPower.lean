import SparseWitness

/-!
An elementary quantitative loss for the generating polynomial.
At the constant-gap exponent the eighth power of each local
factor pays for the cube of the successive height ratio.
-/
noncomputable section
namespace Limit251
open Zero251

def defect (x : ℝ) := 1 - (x-1)^2/6561

def rest (x : ℝ) :=
  65536+655360*x+3080192*x^2+3410239*x^3+1739462*x^4+444529*x^5+
  (43412-1487*x-58*x^2-x^3)*x^6

variable {x B H : ℝ}

theorem remainder_bound (p : 0 < x) (q : x < 2) : 65536 ≤ rest x := by
  have a : x^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ p.le q.le 2
  have b : x^3 ≤ (2:ℝ)^3 := pow_le_pow_left₀ p.le q.le 3
  have h : 0 ≤ 43412-1487*x-58*x^2-x^3 := by linarith only [a,b,q]
  have w : 0 ≤ 655360*x+3080192*x^2+3410239*x^3+1739462*x^4+444529*x^5+
      (43412-1487*x-58*x^2-x^3)*x^6 := by positivity
  unfold rest
  linarith only [w]

theorem eighth_identity (x : ℝ) :
    (4+4*x)^8-(7+x)^8*x^3 = (x-1)^2*rest x := by
  unfold rest
  ring

theorem loss_at (p : 0 < x) (q : x < 2) : ((7+x)/(4+4*x))^8*x^3 ≤ defect x := by
  have a : (4+4*x)^8 ≤ (12:ℝ)^8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
  have b : (4+4*x)^8 ≤ 6561*rest x := by linarith only [a,remainder_bound p q]
  have t := mul_le_mul_of_nonneg_left b (sq_nonneg (x-1))
  unfold defect
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [t,eighth_identity x]

theorem loss_ratio (p : 0 < B) (h : 0 < H) (q : H < 2*B) :
    (odds B H+3/4)^8 * H^3 ≤ defect (H/B) * B^3 := by
  have e : odds B H+3/4 = (7+H/B)/(4+4*(H/B)) := by
    unfold odds
    field_simp
    ring
  have a := loss_at (div_pos h p) ((div_lt_iff₀ p).mpr q)
  rw [← e,div_pow,mul_div_assoc',div_le_iff₀ (by positivity)] at a
  exact a

theorem budget_ratio (p : 0 < B) (h : 0 < H) :
    (odds B H+1/2)^2 * H ≤ (3/4)^2 * B := by
  unfold odds
  field_simp
  nlinarith only [mul_nonneg p.le (sq_nonneg (B-H))]

end Limit251
#print axioms Limit251.loss_at
#print axioms Limit251.loss_ratio
#print axioms Limit251.budget_ratio
