import PriceRange

/-!
One positive continued fraction digit, including a possible
initial repeated denominator one.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def advance (u v : Col) (a : ℕ) : Col := (u.1+a*v.1,u.2+a*v.2)

variable {a C : ℕ} {u v : Col} {x : ℝ}

theorem Unity.advance (h : Unity u v) (a : ℕ) : Unity v (Principal251.advance u v a) := by
  unfold Unity at h ⊢
  simp only [Principal251.advance,Nat.cast_add,Nat.cast_mul]
  rw [show (v.1:ℤ)*(u.2+a*(v.2:ℤ))-(u.1+a*(v.1:ℤ))*(v.2:ℤ) =
     -((u.1:ℤ)*v.2-(v.1:ℤ)*u.2) by ring,abs_neg,h]

theorem pull_error {y z : ℝ} (s : y*z < 0) (l : 1 ≤ x) :
    (z-x*y)*y < 0 ∧ |y| < |z-x*y| := by
  have n : 0 ≤ x := le_trans zero_le_one l
  constructor
  · nlinarith only [s,mul_nonneg n (sq_nonneg y)]
  rw [← sq_lt_sq]
  have h : y^2 ≤ (x*y)^2 := by
    rw [sq_le_sq,abs_mul,abs_of_nonneg n]
    exact le_mul_of_one_le_left (abs_nonneg y) l
  nlinarith only [h,mul_neg_of_pos_of_neg (lt_of_lt_of_le zero_lt_one l) s,sq_nonneg z]

theorem pull_back (l : 1 ≤ a) (h : Straddle x v (advance u v a)) : Straddle x u v := by
  have w := pull_error h.1 (by exact_mod_cast l : (1:ℝ) ≤ a)
  have e : err x (advance u v a) - (a:ℝ)*err x v = err x u := by
    simp only [err,advance,Nat.cast_add,Nat.cast_mul]
    ring
  rw [e] at w
  exact w

theorem digit_covers (l : 1 ≤ a) (k : a+2 ≤ allowance C v.2) :
    Covers C (u,v) (v,advance u v a) := by
  rintro ⟨h,p,t⟩
  change Unity u v at h
  change 0 < v.2 at p
  change u.2 ≤ v.2 at t
  have d : v.2 ≤ (advance u v a).2 :=
    le_trans (Nat.le_mul_of_pos_left _ l) (Nat.le_add_left _ _)
  have w := h.advance a
  refine ⟨⟨w,p.trans_le d,d⟩,d,?_⟩
  intro x y
  refine ⟨pull_back l y,fun b i j => w.covers y p i j ?_⟩
  have f := Nat.mul_le_mul_right v.2 k
  simp only [advance]
  nlinarith only [f,t]

end Principal251
#print axioms Principal251.Unity.advance
#print axioms Principal251.pull_error
#print axioms Principal251.pull_back
#print axioms Principal251.digit_covers
