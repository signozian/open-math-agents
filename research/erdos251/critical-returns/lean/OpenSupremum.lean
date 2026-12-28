import RationalMargin
import PinnedArc

/-!
For an open critical arc, irrationality is equivalent to the sharp
uniform upper bound being the true least upper bound. It is never
attained by a finite interval.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def rates (x r : ℝ) : Set ℝ :=
  {v | ∃ M : ℕ, 0 < M ∧ (openCount x r M:ℝ)/M = v}

variable {x r : ℝ} {p : ℤ} {q M : ℕ} {a : ℚ}

theorem Critical.rate_gap (g : Critical x r p q) (e : x=a) (s : 0 < M) :
    (openCount x r M:ℝ)/M < 2*r-1/(a.den:ℝ)^2 := by
  have h : 0 < (M:ℝ) := by exact_mod_cast s
  have z : 0 < (a.den:ℝ) := by exact_mod_cast a.den_pos
  rw [div_lt_iff₀ h]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (a.den:ℝ))
  have f : (a.den:ℝ)^2*((1/(a.den:ℝ)^2)*M)=M := by field_simp
  linarith only [f,g.scaled_margin e s]

theorem Critical.approach (g : Critical x r p q) (h : Irrational x)
    {c : ℝ} (k : c < 2*r) : ∃ z ∈ rates x r, c < z := by
  have p := sub_pos.mpr k
  obtain ⟨n,f⟩ := exists_nat_gt (2/(2*r-c))
  have t := (div_lt_iff₀ p).mp f
  have u : 0 < (n:ℝ) := lt_trans (by positivity) f
  refine ⟨_,⟨n,by exact_mod_cast u,rfl⟩,(lt_div_iff₀ u).mpr ?_⟩
  linarith only [t,g.near_open h n]

theorem Critical.rate_upper (g : Critical x r p q) {v : ℝ}
    (h : v ∈ rates x r) : v < 2*r := by
  obtain ⟨M,s,rfl⟩ := h
  rw [div_lt_iff₀ (by exact_mod_cast s : (0:ℝ)<M)]
  linarith only [g.strict s]

theorem Critical.supremum (g : Critical x r p q) :
    Irrational x ↔ IsLUB (rates x r) (2*r) := by
  constructor
  · intro h
    refine ⟨fun _ a => (g.rate_upper a).le,?_⟩
    intro d v
    by_contra! s
    obtain ⟨z,y,e⟩ := g.approach h s
    exact e.not_ge (v y)
  intro h
  by_contra f
  obtain ⟨a,e⟩ := exists_rat_of_not_irrational f
  have k : 2*r-1/(a.den:ℝ)^2 ∈ upperBounds (rates x r) := by
    rintro _ ⟨M,l,rfl⟩
    exact (g.rate_gap e l).le
  have t := h.2 k
  exact (sub_lt_self _ (by have := a.den_pos;positivity : (0:ℝ)<1/(a.den:ℝ)^2)).not_ge t

theorem pinned_open_iff : (type_of% @Erdos251.erdos_251) ↔
    IsLUB (rates Remote251.total delta) (2*delta) := pinned_critical.supremum

end Return251
#print axioms Return251.Critical.rate_gap
#print axioms Return251.Critical.approach
#print axioms Return251.Critical.rate_upper
#print axioms Return251.Critical.supremum
#print axioms Return251.pinned_open_iff
