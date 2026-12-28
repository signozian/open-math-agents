import ExactOffsets

/-!
An explicit uniform relative error at every translation and
real center for either parity. The final comparison uses two
linear inequalities and the positive length of the interval.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def samples (n : ℕ) (L : ℤ) (y : ℝ) :=
  (visits (Ico L (L+halfLength n)) (2*refSum n) y (radius n/8)).card

variable {n : ℕ}

theorem margin_bound (p : 0 < n) :
    0 ≤ allowance23 n ∧ 2*allowance23 n ≤ halfLength n ∧
       1352000000*(allowance23 n:ℝ) ≤ lengthAt n := by
  have v := halfLength_eq p
  have t : (0:ℝ) ≤ allowance23 n := by
    have u : 0 ≤ allowance23 n := Int.floor_nonneg.mpr (by positivity)
    exact_mod_cast u
  have y : (allowance23 n:ℝ) ≤ (lengthAt n:ℝ)/1352000000 := Int.floor_le _
  have w : (2:ℝ)*allowance23 n ≤ halfLength n := by linarith only [v,y,t]
  exact ⟨by exact_mod_cast t,by exact_mod_cast w,by linarith only [y]⟩

theorem mesh_cost (n : ℕ) :
    2*(mesh n:ℝ)*(radius n/8+offset n) = (↑(338000004:ℤ):ℝ) ∧
    2*(mesh n:ℝ)*(radius n/8-offset n) = (↑(337999996:ℤ):ℝ) := by
  unfold mesh offset
  push_cast
  constructor <;> linarith only [radial n]

theorem sample_range (p : 0 < n) (s : Precision n) (L : ℤ) (y : ℝ) :
    ((halfLength n:ℝ)-2*allowance23 n)*337999996 ≤ (mesh n:ℝ)*samples n L y ∧
    (mesh n:ℝ)*samples n L y ≤ ((halfLength n:ℝ)+2*allowance23 n)*338000004 := by
  have f : 1352000000 ≤ mesh n := le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (by norm_num))
  have z : 0 < mesh n := by omega
  have b := margin_bound p
  have a := s.dense.floor z b.2.1 (by norm_num) (by omega) (mesh_cost n).2 L y
  have c := s.dense.ceiling z b.1 b.2.1 (by norm_num) (by omega) (mesh_cost n).1 L y
  push_cast at a c
  exact ⟨a,c⟩

theorem normalized_rate (p : 0 < n) (s : Precision n) (L : ℤ) (y : ℝ) :
    (2:ℝ)^26 * |8*(samples n L y:ℝ)-height n^4| < height n^4 := by
  obtain ⟨a,b⟩ := sample_range p s L y
  have c := halfLength_eq p
  have d := (margin_bound p).2.2
  have e : (0:ℝ) < lengthAt n := by exact_mod_cast length_pos n
  unfold mesh at a b
  unfold lengthAt at c d e
  push_cast at a b c d e
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^n by positivity)
  rw [← mul_assoc,← abs_of_pos (by positivity : (0:ℝ)<2^n*2^26),← abs_mul,abs_lt]
  unfold height
  constructor <;> linarith only [a,b,c,d,e]

end Projective251
#print axioms Projective251.margin_bound
#print axioms Projective251.mesh_cost
#print axioms Projective251.sample_range
#print axioms Projective251.normalized_rate
