import CriticalLevels

/-!
Separate the two possible endpoint contributions, including
coincidences with a rational orbit. No half-open endpoint is
counted twice.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def endpoint (x t : ℝ) (n : ℕ) : Prop :=
  ∃ z : ℤ, (n:ℝ)*x-z=t

def strictHit (x r : ℝ) (n : ℕ) : Prop := ∃ z : ℤ, |(n:ℝ)*x-z| < r

def edgeSet (x t : ℝ) (M : ℕ) :=
  (Icc 1 M).filter (endpoint x t)

def openCount (x r : ℝ) (M : ℕ) :=
  ((Icc 1 M).filter (strictHit x r)).card

variable {x r : ℝ} {p : ℤ} {q n M : ℕ}

theorem closed_iff :
    inside (n*x) r ↔ touched x r n ∨ (0 ≤ r ∧ endpoint x r n) := by
  unfold inside touched between endpoint
  push_cast
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨l,u⟩ := abs_le.mp h
    rcases u.eq_or_lt with e|e
    · exact Or.inr ⟨(abs_nonneg _).trans h,z,e⟩
    exact Or.inl ⟨z,l,e⟩
  rintro (⟨z,l,u⟩|⟨a,z,v⟩)
  · exact ⟨z,abs_le.mpr ⟨l,u.le⟩⟩
  exact ⟨z,by rw [v,abs_of_nonneg a]⟩

theorem half_iff (l : 0 < r) :
    touched x r n ↔ strictHit x r n ∨ endpoint x (-r) n := by
  unfold touched between strictHit endpoint
  push_cast
  constructor
  · rintro ⟨z,a,b⟩
    rcases a.eq_or_lt with e|e
    · exact Or.inr ⟨z,e.symm⟩
    exact Or.inl ⟨z,abs_lt.mpr ⟨e,b⟩⟩
  rintro (⟨z,h⟩|⟨z,h⟩)
  · exact ⟨z,(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩
  exact ⟨z,h.ge,by rw [h];linarith only [l]⟩

theorem Critical.exclusive (g : Critical x r p q) (f : touched x r n)
    (y : endpoint x r n) : False := by
  obtain ⟨a,l,u⟩ := f
  obtain ⟨b,h⟩ := y
  push_cast at l u
  have v : (b:ℝ) < a := by linarith only [u,h]
  have k : (b:ℝ)+1 ≤ a := by
    exact_mod_cast (show b+1 ≤ a from (by exact_mod_cast v : b < a))
  linarith only [l,h,k,g.small]

theorem Critical.strict_exclusive (g : Critical x r p q) (f : strictHit x r n)
    (y : endpoint x (-r) n) : False := by
  obtain ⟨a,t⟩ := f
  obtain ⟨b,h⟩ := y
  obtain ⟨l,u⟩ := abs_lt.mp t
  have v : (a:ℝ) < b := by linarith only [l,h]
  have k : (a:ℝ)+1 ≤ b := by
    exact_mod_cast (show a+1 ≤ b from (by exact_mod_cast v : a < b))
  linarith only [u,h,k,g.small]

end Return251
#print axioms Return251.closed_iff
#print axioms Return251.half_iff
#print axioms Return251.Critical.exclusive
#print axioms Return251.Critical.strict_exclusive
