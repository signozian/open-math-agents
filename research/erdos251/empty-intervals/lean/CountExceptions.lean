import ScaleGrowth

/-!
Only logarithmically many scales can be exceptional. There are
no prime distribution hypotheses, numerical samples or unknown
constants in the bound.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {N t u : ℕ}

theorem doubling_bound (s : Finset ℕ) (f : ℕ → ℝ)
    (l : ∀ i ∈ s, 2 ≤ f i)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → 2*f i ≤ f j)
    (B : ℝ) (p : 1 ≤ B) (b : ∀ i ∈ s, f i ≤ B) :
    (2:ℝ)^s.card ≤ B := by
  induction s using Finset.induction_on_max generalizing B with
  | empty => simpa using p
  | insert a s z ih =>
    have q := mem_insert_self a s
    have y : a ∉ s := fun v => (z a v).false
    have g := ih (fun i v => l i (mem_insert_of_mem v))
      (fun i v j w => h i (mem_insert_of_mem v) j (mem_insert_of_mem w))
      (f a/2) (by linarith only [l a q]) (fun i v => by
        linarith only [h i (mem_insert_of_mem v) a q (z i v)])
    rw [card_insert_of_notMem y,pow_succ]
    linarith only [g,b a q]

def exceptions (N : ℕ) := (Icc 64 N).filter exceptional

def heightBudget (N : ℕ) := (N+1)^3*cap (251*N)

theorem heightBudget_pos (N : ℕ) : 0 < heightBudget N := by
  unfold heightBudget cap
  positivity

theorem exception_count (N : ℕ) :
    (exceptions N).card ≤ Nat.log 2 (heightBudget N) := by
  have idx (i : ℕ) (v : i ∈ exceptions N) : 64 ≤ i ∧ i ≤ N :=
    mem_Icc.mp (mem_filter.mp v).1
  have low (i : ℕ) (v : i ∈ exceptions N) : 0 < i := by have := idx i v;omega
  have b := doubling_bound (exceptions N) potential
    (fun i v => potential_lower (low i v))
    (fun i v _ w r => potential_double (low i v) r (mem_filter.mp v).2 (mem_filter.mp w).2)
    (heightBudget N) (by exact_mod_cast heightBudget_pos N)
    (fun i v => potential_upper (idx i v).2)
  apply (Nat.le_log_iff_pow_le (by decide) (heightBudget_pos N).ne').mpr
  exact_mod_cast b

end Interval251
#print axioms Interval251.doubling_bound
#print axioms Interval251.heightBudget_pos
#print axioms Interval251.exception_count
