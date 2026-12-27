import PositiveStep
import StepMass

/-!
The allowed number of omitted primes may tend to infinity arbitrarily
slowly. The shift is bounded by that allowance times an observable
average spacing. All checks still use a finite prefix of primes.
-/
noncomputable section
namespace LocalShift251
open Finset Filter Remote251

def averageRule (k : ℕ → ℕ) : Rule :=
  ⟨k,k,fun r => range (k r * sizePerRank r + 1)⟩

def missing (B : Rule) (a : ℕ) : Finset ℕ := by
  classical
  exact (range a).filter fun i => ¬ Live B id (a+1+i)

variable {k : ℕ → ℕ} {r e u : ℕ}

theorem step_valid (p : 0 < e) (w : e ≤ r) (b : e ≤ k r)
    (l : 0 < u) (t : u ≤ k r*sizePerRank r) :
    valid (averageRule k) r r u (Ico r (r+e)) := by
  simp only [valid,averageRule,mem_range,Nat.card_Ico]
  refine ⟨?_,by omega,by omega,l,by omega⟩
  intro i h
  have a := mem_Ico.mp h
  exact mem_Ico.mpr ⟨a.1,by omega⟩

theorem average_step {q : ℚ} (eq : classicalTotal = (q:ℝ))
    (g : Tendsto k atTop atTop) :
    ∃ e : ℕ, 0 < e ∧ ∀ᶠ r in atTop, ¬ Live (averageRule k) id r →
      (k r:ℝ)*sizePerRank r < T (r+e)-T r := by
  obtain ⟨e,p,h⟩ := positive_step eq
  refine ⟨e,p,?_⟩
  filter_upwards [h,linear_regular.exact_test eq,eventually_ge_atTop e,
    g.eventually (eventually_ge_atTop e)] with r s ch w b dead
  obtain ⟨u,l,t⟩ := s
  by_contra! small
  rw [t] at small
  have ok := step_valid p w b l (show u ≤ k r*sizePerRank r by exact_mod_cast small)
  apply dead
  apply live_iff.mpr
  refine ⟨_,_,ok,(ch _ ok.bound.1 ok.bound.2 u).mpr ?_⟩
  exact (interval_shift w).trans t

theorem few_missing {q : ℚ} (eq : classicalTotal = (q:ℝ))
    (g : Tendsto k atTop atTop) :
    ∃ e : ℕ, 0 < e ∧ ∀ K : ℕ, ∀ᶠ a in atTop,
      (missing (averageRule k) a).card*K ≤ 2*a*e := by
  classical
  obtain ⟨e,p,step⟩ := average_step eq g
  refine ⟨e,p,fun K => ?_⟩
  obtain ⟨N,h⟩ := eventually_atTop.1 (step.and (g.eventually (eventually_ge_atTop K)))
  filter_upwards [far_bound,eventually_ge_atTop N,eventually_ge_atTop e] with a b l u
  apply excess_card u b
  · exact filter_subset _ _
  intro i hi
  have off := (mem_filter.mp hi).2
  obtain ⟨s,r⟩ := h (a+1+i) (by omega)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast r : (K:ℝ) ≤ k (a+1+i))
    (Nat.cast_nonneg _)).trans (s off).le

end LocalShift251
#print axioms LocalShift251.step_valid
#print axioms LocalShift251.average_step
#print axioms LocalShift251.few_missing
