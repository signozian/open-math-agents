import TerminalRate

/-!
The optimum over open arcs need not be attained. At a critical
radius the failure of attainment, its value at the upper bound and
its irrationality are each equivalent to irrationality of the step.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def bestOpen (x r : ℝ) := sSup (rates x r)
def factor (x r : ℝ) (q : ℕ) := 1/((q:ℝ)*bestOpen x r)

variable {x r : ℝ} {p : ℤ} {q : ℕ}

theorem exists_rate (x r : ℝ) : (rates x r).Nonempty :=
  ⟨_,1,by decide,rfl⟩

theorem Critical.least (g : Critical x r p q) :
    IsLUB (rates x r) (bestOpen x r) := by
  have b : BddAbove (rates x r) := ⟨2*r,fun _ h => (g.rate_upper h).le⟩
  exact isLUB_csSup (exists_rate x r) b

theorem Critical.ceiling (g : Critical x r p q) : bestOpen x r ≤ 2*r :=
  g.least.2 (fun _ h => (g.rate_upper h).le)

theorem Critical.tight (g : Critical x r p q) :
    Irrational x ↔ bestOpen x r = 2*r := by
  rw [g.supremum]
  exact ⟨fun h => g.least.unique h,fun h => h ▸ g.least⟩

theorem Critical.unattained (g : Critical x r p q) :
    Irrational x ↔ bestOpen x r ∉ rates x r := by
  constructor
  · intro h u
    exact (g.rate_upper u).ne (g.tight.mp h)
  intro h
  by_contra f
  obtain ⟨a,e⟩ := exists_rat_of_not_irrational f
  obtain ⟨y,b⟩ := g.rational_peak e
  exact h (by unfold bestOpen;rw [b.csSup_eq];exact b.1)

theorem Critical.factor_iff (g : Critical x r p q) :
    Irrational x ↔ Irrational (factor x r q) := by
  constructor
  · intro h
    have e : Irrational r := by
      rw [← g.residual]
      exact (h.natCast_mul g.pos.ne').sub_intCast _
    rw [factor,g.tight.mp h,one_div]
    have t : Irrational (2*r) := by
      simpa using e.natCast_mul (show (2:ℕ) ≠ 0 by decide)
    exact (t.natCast_mul g.pos.ne').inv
  intro h
  by_contra f
  obtain ⟨M,l,e⟩ := not_not.mp (mt g.unattained.mpr f)
  apply h.ne_rat (1/((q:ℚ)*((openCount x r M:ℚ)/M)))
  rw [factor,← e]
  push_cast
  rfl

open Remote251

theorem pinned_factor_iff : (type_of% @Erdos251.erdos_251) ↔
    Irrational (factor total delta targetReturn) :=
  pinned_critical.factor_iff

end Return251
#print axioms Return251.exists_rate
#print axioms Return251.Critical.least
#print axioms Return251.Critical.ceiling
#print axioms Return251.Critical.tight
#print axioms Return251.Critical.unattained
#print axioms Return251.Critical.factor_iff
#print axioms Return251.pinned_factor_iff
