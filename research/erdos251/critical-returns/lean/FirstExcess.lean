import ExactTimes

/-!
The closed count at a critical radius has exactly two possible
values before its first exceptional length. A rational denominator
is recovered by subtracting q from that first length.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def TwoValues (x r : ℝ) (M : ℕ) : Prop :=
  countZero x r M = number r M ∨ countZero x r M = number r M+1

variable {x r : ℝ} {p : ℤ} {q M : ℕ} {a : ℚ}

theorem Critical.before (g : Critical x r p q) (h : M < q) :
    countZero x r M = 0 ∧ number r M = 0 := by
  have f := g.level_mono (by exact_mod_cast h.le : (M:ℤ) ≤ q)
  rw [g.initial] at f
  have e : number r M = 0 := Int.toNat_eq_zero.mpr f
  have d : edgeSet x r M = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i u
    obtain ⟨b,z⟩ := mem_filter.mp u
    exact h.not_ge ((g.right_late z).trans (mem_Icc.mp b).2)
  have y := (g.card M).1
  rw [g.closed,d,card_empty]
  omega

theorem Critical.band (g : Critical x r p q) (M : ℕ) :
    countZero x r (M+q) = number r (M+q) + (edgeSet x 0 M).card ∨
    countZero x r (M+q) = number r (M+q) + (edgeSet x 0 M).card+1 := by
  obtain ⟨a,b⟩ := g.card (M+q)
  rw [g.closed,g.upper_count]
  omega

theorem Critical.two (g : Critical x r p q) (h : (edgeSet x 0 (M-q)).card=0) :
    TwoValues x r M := by
  rcases lt_or_ge M q with l|l
  · obtain ⟨a,b⟩ := g.before l
    exact Or.inl (a.trans b.symm)
  have d := g.band (M-q)
  rw [h,Nat.sub_add_cancel l,add_zero] at d
  exact d

theorem Critical.first_excess (g : Critical x r p q) (e : x=a) :
    (∀ M : ℕ, M < a.den+q → TwoValues x r M) ∧
    countZero x r (a.den+q) = number r (a.den+q)+2 := by
  constructor
  · intro n v
    apply g.two
    rw [rational_count e]
    exact Nat.div_eq_of_lt (by have := a.den_pos;omega)
  have y := g.closed_on_return a.den_pos ((aligned e).mpr (dvd_refl _))
  rwa [rational_count e,Nat.div_self a.den_pos] at y

theorem Critical.criterion (g : Critical x r p q) :
    Irrational x ↔ ∀ M : ℕ, TwoValues x r M := by
  constructor
  · exact fun h _ => g.two (irrational_count h _)
  intro v
  by_contra! h
  obtain ⟨a,e⟩ := exists_rat_of_not_irrational h
  have f := (g.first_excess e).2
  have y := v (a.den+q)
  unfold TwoValues at y
  omega

end Return251
#print axioms Return251.Critical.before
#print axioms Return251.Critical.band
#print axioms Return251.Critical.two
#print axioms Return251.Critical.first_excess
#print axioms Return251.Critical.criterion
