import DecimalData

/-!
The open-arc rate is the supremum of the nonnegative frequencies
at all smaller closed radii. This identifies the factor above as
an actual jump of a monotone function.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def closedRates (x r : ℝ) : Set ℝ :=
  {y | ∃ M : ℕ, 0 < M ∧ (countZero x r M:ℝ)/M = y}

def bestClosed (x r : ℝ) := sSup (closedRates x r)

variable {x r : ℝ} {p : ℤ} {q A : ℕ}

theorem profile_peak (p : 0 < q) (g : Profile x r q 1) :
    IsGreatest (closedRates x r) (1/q) := by
  constructor
  · refine ⟨q,p,?_⟩
    rw [g.2.1 q (by rw [Nat.div_self p]),Nat.div_self p,Nat.cast_one]
  rintro _ ⟨M,l,rfl⟩
  rw [div_le_div_iff₀ (by exact_mod_cast l) (by exact_mod_cast p),one_mul]
  exact_mod_cast g.1 M

theorem Jump.identity (g : Jump x r q A) (p : 0 < q) :
    bestClosed x r / bestOpen x r = factor x r q := by
  rw [bestClosed,(profile_peak p g.2.1).csSup_eq,factor,div_div]

theorem Critical.positive_rate (g : Critical x r p q) : 0 < bestOpen x r := by
  by_cases h : Irrational x
  · rw [g.tight.mp h]
    exact mul_pos (by norm_num) g.active
  obtain ⟨a,e⟩ := exists_rat_of_not_irrational h
  have f := (aligned e (m:=a.den)).mpr (dvd_refl _)
  obtain ⟨z,t⟩ := f
  have l : 0 < openCount x r a.den := by
    apply card_pos.mpr
    exact ⟨a.den,mem_filter.mpr ⟨mem_Icc.mpr ⟨a.den_pos,le_rfl⟩,
      z,by rw [t,abs_zero];exact g.active⟩⟩
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast l) (by exact_mod_cast a.den_pos))
    (g.least.1 ⟨a.den,a.den_pos,rfl⟩)

theorem best_closed_upper (x r : ℝ) : IsLUB (closedRates x r) (bestClosed x r) := by
  apply isLUB_csSup
  · exact ⟨_,1,by decide,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨m,u,rfl⟩
  rw [div_le_iff₀ (by exact_mod_cast u),one_mul]
  have h : countZero x r m ≤ m := by
    unfold countZero
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact_mod_cast h

end Return251
#print axioms Return251.profile_peak
#print axioms Return251.Jump.identity
#print axioms Return251.Critical.positive_rate
#print axioms Return251.best_closed_upper
