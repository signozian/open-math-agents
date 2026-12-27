import FirstLabel

/-!
The first-label test follows from the true shift equation, even
with an explicit error. The parameter k counts the kept letters after
the first omission and b counts the preceding unchanged positions.
-/
noncomputable section
namespace LocalShift251
open Finset Remote251 Zero251 Erase251

def rest (A : Finset ℕ) (n j k : ℕ) : ℤ :=
  closed A n - (2:ℤ)^k*pre j

def forecast (n j k : ℕ) : ℝ := 2^k*T (j+1)-2*T n

variable {r b n k : ℕ} {A : Finset ℕ}

theorem test_identity (c : kept A n = r+b+k) (u : ℕ) :
    2*(rest A n (r+b) k:ℝ)-forecast n (r+b) k -
      2^k*((p (r+b):ℤ)+2^(b+1)*(u:ℝ)) =
    2^(k+b+1)*(2^r*(front A n-classicalTotal)-u) := by
  have s := Limit251.normalized_word A n
  rw [c,pow_add,pow_add] at s
  rw [forecast,orig (r+b),T,← classicalTotal_eq,rest]
  push_cast
  rw [pow_add (2:ℝ) r b,pow_succ (2:ℝ) (k+b),pow_add (2:ℝ) k b,
      pow_succ (2:ℝ) b]
  linarith only [s]

theorem test_of_shift (c : kept A n = r+b+k) {u : ℕ} {δ : ℝ}
    (h : |2^r*(front A n-classicalTotal)-u| ≤ δ) :
    Test k b (forecast n (r+b) k) (2^(k+b+1)*δ)
      (rest A n (r+b) k) (p (r+b)) u := by
  unfold Test
  rw [test_identity c,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(k+b+1))]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem test_exact {w u : ℕ} (c : kept A (r+w) = r+b+k)
    (h : Exact r w u A) :
    Test k b (forecast (r+w) (r+b) k) 0
      (rest A (r+w) (r+b) k) (p (r+b)) u := by
  have z : |2^r*(front A (r+w)-classicalTotal)-u| ≤ 0 := by
    rw [show 2^r*(front A (r+w)-classicalTotal)=(u:ℝ) from h,sub_self,abs_zero]
  simpa only [mul_zero] using test_of_shift c z

end LocalShift251
#print axioms LocalShift251.test_identity
#print axioms LocalShift251.test_of_shift
#print axioms LocalShift251.test_exact
