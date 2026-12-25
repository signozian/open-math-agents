import CirclePhase

/-!
Exact comparison of one gap to a geometric reference law. The values of
the function can depend on positions already observed. The continuation
value t(h) is the reference conditional mean beyond age h.
-/
noncomputable section
namespace Phase251
open Finset

def clock (f t : ℕ → ℂ) (h : ℕ) := f h - t h

theorem clock_bound (f t : ℕ → ℂ) (b : ℝ) (h : ℕ)
    (hf : ‖f h‖ ≤ b) (ht : ‖t h‖ ≤ b) :
    ‖clock f t h‖ ≤ 2*b := by
  rw [clock,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hf ht)

theorem clock_identity (f t : ℕ → ℂ) (p : ℂ) (g : ℕ)
    (law : ∀ h, t h = p * f (h+1) + (1-p)*t (h+1)) :
    clock f t g - p * ∑ j ∈ range g, clock f t (j+1) = f g - t 0 := by
  have one (j : ℕ) : p * clock f t (j+1) = -(t (j+1)-t j) := by
    unfold clock
    linear_combination -(law j)
  rw [mul_sum,clock]
  simp_rw [one]
  rw [sum_neg_distrib,sum_range_sub]
  ring

theorem tail_shift (B : ℕ → ℕ → ℂ) (t : ℕ → ℕ → ℂ) (D : ℕ → ℕ → ℂ)
    (n J : ℕ)
    (law : ∀ i, B i (n+i+1) = t i (n+i) + D i (n+i))
    (glue : ∀ i, t (i+1) (n+i+1) = B i (n+i+1)) :
    t J (n+J) - t 0 n = ∑ i ∈ range J, D i (n+i) := by
  let F (i : ℕ) := t i (n+i)
  have e (i : ℕ) : D i (n+i) = F (i+1) - F i := by
    unfold F
    rw [← Nat.add_assoc,glue,law]
    ring
  simp_rw [e]
  rw [sum_range_sub]
  simp [F]

end Phase251
#print axioms Phase251.clock_identity
#print axioms Phase251.tail_shift
