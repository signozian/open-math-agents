import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
A deterministic selection lemma for groups of arbitrary nonnegative counts.
The only group allowed to be exceptionally large is the one where the
cumulative count first reaches the threshold.
-/
namespace Window251
open Finset

def before (y : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, y i

theorem before_step (y : ℕ → ℕ) (j : ℕ) :
    before y (j+1) = before y j + y j := Finset.sum_range_succ _ _

theorem locate (y : ℕ → ℕ) (j k : ℕ) (hk : k < before y j) :
    ∃ i < j, ∃ t < y i, k = before y i + t := by
  induction j with
  | zero => simp [before] at hk
  | succ j ih =>
    rw [before_step] at hk
    by_cases earlier : k < before y j
    · obtain ⟨i,hi,t,ht,h⟩ := ih earlier
      exact ⟨i,by omega,t,ht,h⟩
    · exact ⟨j,by omega,k-before y j,by omega,by omega⟩

def ready (y : ℕ → ℕ) (m b r : ℕ) : Prop :=
  ∃ j < m, b ≤ before y j ∧ (j+1)*r < y j

theorem no_group (y : ℕ → ℕ) (m b r R : ℕ) (hmax : ∀ i < m, y i ≤ R)
    (miss : ¬ready y m b r) :
    before y m ≤ b+R+m*(m*r) := by
  induction m with
  | zero => simp [before]
  | succ m ih =>
    rw [before_step]
    have h := hmax m (by omega)
    by_cases hit : b ≤ before y m
    · have hlast : y m ≤ (m+1)*r :=
        le_of_not_gt (fun e => miss ⟨m,by omega,hit,e⟩)
      have prev := ih (fun i hi => hmax i (by omega)) (by
        rintro ⟨i,hi,left,right⟩
        exact miss ⟨i,by omega,left,right⟩)
      have hroom : m*(m*r) + (m+1)*r ≤ (m+1)*((m+1)*r) := by
        nlinarith
      omega
    · omega

def largest (y : ℕ → ℕ) (m : ℕ) := (range m).sup y

theorem largest_le_squares (y : ℕ → ℕ) (m : ℕ) :
    (largest y m : ℝ)^2 ≤ ∑ j ∈ range m, (y j:ℝ)^2 := by
  induction m with
  | zero => simp [largest]
  | succ m ih =>
    have step : largest y (m+1) = max (largest y m) (y m) := by
      simp only [largest,range_add_one,Finset.sup_insert,max_comm]
    rw [step, Finset.sum_range_succ]
    rcases le_total (largest y m) (y m) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rw [max_eq_left h]
      exact ih.trans (le_add_of_nonneg_right (sq_nonneg _))

theorem choose_group (y : ℕ → ℕ) (m b r : ℕ)
    (many : b+largest y m + m*(m*r) < before y m) :
    ready y m b r := by
  by_contra miss
  exact many.not_ge (no_group y m b r (largest y m)
    (fun i hi => Finset.le_sup (f := y) (mem_range.mpr hi)) miss)

end Window251

#print axioms Window251.locate
#print axioms Window251.no_group
#print axioms Window251.largest_le_squares
#print axioms Window251.choose_group
