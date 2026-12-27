import AverageCriterion

/-!
This specialization separates the finite displacement calculation
from the analytic supply result. Only the latter is assumed in the
fixed-shift converse. The vanishing implication needs no input.
-/
noncomputable section
namespace LocalShift251
open Finset Filter Remote251

def fixedRule (length budget : ℕ → ℕ) (u : ℕ) : Rule :=
  ⟨length,budget,fun _ => {u}⟩

def Realizations (length budget : ℕ → ℕ) (u r : ℕ) :=
  ∃ A : Finset ℕ, A ⊆ Ico r (r+min r (length r)) ∧
    0 < A.card ∧ A.card ≤ budget r ∧ Exact r r u A

def Frequent (length budget : ℕ → ℕ) (u : ℕ) :=
  ∀ q : ℚ, classicalTotal = (q:ℝ) → ∀ᶠ a : ℕ in atTop,
    ∃ r : ℕ, a < r ∧ r ≤ 2*a ∧ Realizations length budget u r

variable {length budget : ℕ → ℕ} {u : ℕ}

theorem live_fixed {q : ℚ} (p : 0 < u) (eq : classicalTotal = (q:ℝ)) :
    ∀ᶠ r in atTop, Live (fixedRule length budget u) id r ↔
      Realizations length budget u r := by
  filter_upwards [linear_regular.exact_test eq] with r g
  rw [live_iff]
  constructor
  · rintro ⟨A,v,ok,t⟩
    have h : v=u := mem_singleton.mp ok.2.2.2.2
    subst v
    exact ⟨A,ok.1,ok.2.1,ok.2.2.1,(g _ ok.bound.1 ok.bound.2 _).mp t⟩
  · rintro ⟨A,h,y,c,t⟩
    have ok : valid (fixedRule length budget u) r r u A :=
      ⟨h,y,c,p,mem_singleton_self u⟩
    exact ⟨A,u,ok,(g _ ok.bound.1 ok.bound.2 _).mpr t⟩

theorem Frequent.supply (g : Frequent length budget u) (p : 0 < u) :
    Supply id (Live (fixedRule length budget u) id) := by
  intro q eq
  obtain ⟨N,h⟩ := eventually_atTop.1
    (live_fixed (length:=length) (budget:=budget) p eq)
  filter_upwards [g q eq,eventually_ge_atTop N] with a yes b
  obtain ⟨r,l,t,z⟩ := yes
  exact ⟨r,l,by simp only [id_eq]; omega,(h _ (by omega)).mpr z⟩

theorem shift_three_forward (irr : type_of% @Erdos251.erdos_251) :
    Bands id (Live (fixedRule length budget 3) id) :=
  empty_of_irrational linear_regular irr

theorem shift_three_iff (g : Frequent length budget 3) :
    (type_of% @Erdos251.erdos_251) ↔ Bands id (Live (fixedRule length budget 3) id) :=
  census_iff linear_regular (g.supply (by decide))

end LocalShift251
#print axioms LocalShift251.live_fixed
#print axioms LocalShift251.Frequent.supply
#print axioms LocalShift251.shift_three_forward
#print axioms LocalShift251.shift_three_iff
