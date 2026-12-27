import LocalNumerator

/-!
Use an approximate suffix center, for example a repeated terminal
label behind a guard. The triangle inequality charges the extra
uncertainty before the integer rounding step.
-/
noncomputable section
namespace LocalShift251
open Finset Remote251 Zero251 Erase251

variable {X Y α β : ℝ} {k b r t u : ℕ} {z p : ℤ} {A : Finset ℕ}

theorem Test.transfer (h : Test k b X α z p u) (a : |X-Y| ≤ β) :
    Test k b Y (α+β) z p u := by
  unfold Test at *
  have s := (abs_add_le _ _).trans (add_le_add h a)
  rw [show 2*(z:ℝ)-X-2^k*((p:ℝ)+2^(b+1)*(u:ℝ))+(X-Y) =
      2*z-Y-2^k*(p+2^(b+1)*(u:ℝ)) by ring] at s
  exact s

theorem first_test (c : ∀ i < r+b, i ∉ A) (h : r+b ∈ A)
    (n : ℕ) (eq : n = r+b+1+t) (a : |forecast n (r+b) k-Y| ≤ β)
    (cnt : k = lengthFrom A (r+b+1) t)
    (hit : |2^r*(front A n-classicalTotal)-u| ≤ α) :
    Test k b Y (2^(k+b+1)*α+β) (readFrom A (r+b+1) t) (Remote251.p (r+b)) u := by
  subst n k
  obtain ⟨s,g⟩ := recover_rest c h t
  rw [← g]
  exact (test_of_shift (r:=r) (b:=b) s hit).transfer a

theorem same_observation {v : ℕ} {q y : ℤ}
    (a : Test (k+1) b X α z p u) (g : Test (k+1) b Y α y q v)
    (approx : |X-Y| ≤ β) (m : 2*(α+β)<1) :
    (2:ℤ)^k ∣ z-y := by
  have t := a.transfer approx
  have f : Test (k+1) b Y (α+β) y q v :=
    le_trans g (le_add_of_nonneg_right ((abs_nonneg _).trans approx))
  exact t.low f m

end LocalShift251
#print axioms LocalShift251.Test.transfer
#print axioms LocalShift251.first_test
#print axioms LocalShift251.same_observation
