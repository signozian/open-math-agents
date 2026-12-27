import ParityCriterion

/-!
A distant multiple guarantees a fixed positive proportion of
distant multiples. Only four choices are needed in the local test.
-/
noncomputable section
namespace Carry251

def Away (x : ℝ) := ∀ z : ℤ, 1/3 ≤ |x-z|

theorem nearby_sixth {x : ℝ} (u : ¬ Away x) (v : ¬ Away (2*x)) :
    ∃ a : ℤ, |x-a| < 1/6 := by
  unfold Away at *
  push Not at u v
  obtain ⟨a,l⟩ := u
  obtain ⟨b,r⟩ := v
  rw [one_third l r] at r
  push_cast at r
  refine ⟨a,?_⟩
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp r]

theorem four_points {x y : ℝ} (a : Away y) :
    Away x ∨ Away (x+y) ∨ Away (2*x) ∨ Away (2*(x+y)) := by
  by_contra! h
  obtain ⟨u,t⟩ := nearby_sixth h.1 h.2.2.1
  obtain ⟨v,w⟩ := nearby_sixth h.2.1 h.2.2.2
  have e := a (v-u)
  push_cast at e
  apply e.not_gt
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp t,abs_lt.mp w]

theorem four_multiples {x : ℝ} {a : ℕ} (h : Away (a*x)) (t : ℕ) :
    Away (t*x) ∨ Away ((↑(t+a):ℝ)*x) ∨
    Away ((↑(2*t):ℝ)*x) ∨ Away ((↑(2*(t+a)):ℝ)*x) := by
  push_cast
  rw [add_mul,mul_assoc,mul_assoc,add_mul]
  exact four_points h

end Carry251
#print axioms Carry251.nearby_sixth
#print axioms Carry251.four_points
#print axioms Carry251.four_multiples
