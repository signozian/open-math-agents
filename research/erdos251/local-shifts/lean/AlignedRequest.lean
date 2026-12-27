import ForecastMargin
import HeavyLabels
import TriangularCount
import FixedThree

/-!
Restoring an actual terminal and imposing the shift give one
integer request. The odd class and the binary class can be read
before a mask is chosen.
-/
noncomputable section
namespace LocalShift251

def request (P m : ℤ) (L g u : ℕ) : ℤ := P+2^L*(2^g*(u:ℤ)-m)

variable {L e g u : ℕ} {A Y : ℝ} {P Z m d Q : ℤ}

theorem restored (h : 2^(L+e)*A=(P:ℝ)+Y) :
    2^L*(((Z:ℝ)+Y)/2^L-A) = Z-P+2^L*((2:ℝ)^e-1)*A := by
  rw [pow_add] at h
  rw [mul_sub,mul_div_cancel₀ _ (by positivity : (2:ℝ)^L ≠ 0)]
  linarith only [h]

theorem request_iff (h : 2^(L+e)*A=(P:ℝ)+Y) (c : (2^e-1)*A=(m:ℝ)) :
    (((Z:ℝ)+Y)/2^L-A)/2^g = u ↔ Z=request P m L g u := by
  have s := restored (Z:=Z) h
  have q : 2^L*(((Z:ℝ)+Y)/2^L-A-2^g*u) =
      ((Z-request P m L g u:ℤ):ℝ) := by
    rw [mul_sub,s,request]
    push_cast
    rw [← c]
    ring
  rw [div_eq_iff (by positivity),mul_comm (u:ℝ),← sub_eq_zero,
    ← mul_eq_zero_iff_left (by positivity : (2:ℝ)^L ≠ 0),q,Int.cast_eq_zero,sub_eq_zero]

theorem request_both (L g : ℕ) (a : Q ∣ (u:ℤ)) (b : Q ∣ m) :
    Q*2^L ∣ request P m L g u-P := by
  unfold request
  rw [add_sub_cancel_left,mul_comm Q]
  exact mul_dvd_mul_left _ (dvd_sub (dvd_mul_of_dvd_right a _) b)

theorem odd_clearance {v : ℤ} (grid : (d:ℝ)*A=v)
    (h : d*Q ∣ (2:ℤ)^e-1) :
    ∃ m : ℤ, (2^e-1)*A=(m:ℝ) ∧ Q ∣ m := by
  obtain ⟨k,w⟩ := h
  refine ⟨Q*(k*v),?_,dvd_mul_right ..⟩
  have r : (2:ℝ)^e-1=d*Q*(k:ℝ) := by exact_mod_cast w
  push_cast
  rw [r,← grid]
  ring

theorem add_anchor (p : ℝ) :
    ((Z:ℝ)+p)/2^L = p + (Z-((2:ℝ)^L-1)*p)/2^L := by
  field_simp
  ring

end LocalShift251
#print axioms LocalShift251.restored
#print axioms LocalShift251.request_iff
#print axioms LocalShift251.request_both
#print axioms LocalShift251.odd_clearance
#print axioms LocalShift251.add_anchor
