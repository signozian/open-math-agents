import CriticalBox

/-!
Apply the two-value test to the unedited infinite prime series in
the exact normalization of the pinned statement. The radius is one
fixed error of a kernel-verified integer pair.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

open Remote251

def delta := err total Doubled.finish.2

set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem pinned_critical : Critical total delta Doubled.finish.2.1 targetReturn := by
  have f : Regular Doubled.seed := start_regular 7
  have s := Doubled.full.regular f
  exact box_signs (twice_box precise_box) s.2.1 s.1 (by decide +kernel) (by decide +kernel)

theorem standard_critical : Critical classicalTotal
    (err classicalTotal Panels.finish.2) Panels.finish.2.1 firstReturn := by
  have f : Regular Panels.seed := start_regular 3
  have s := Panels.full.regular f
  exact box_signs precise_box s.2.1 s.1 (by decide +kernel) (by decide +kernel)

theorem pinned_two_iff : (type_of% @Erdos251.erdos_251) ↔
    ∀ M : ℕ, TwoValues total delta M := pinned_critical.criterion

theorem pinned_first (a : ℚ) (e : total=a) :
    (∀ M : ℕ, M < a.den+targetReturn → TwoValues total delta M) ∧
    countZero total delta (a.den+targetReturn) =
        number delta (a.den+targetReturn)+2 := pinned_critical.first_excess e

theorem below_denominator {x r : ℝ} {p : ℤ} {q M B : ℕ}
    (g : Critical x r p q) (d : ∀ a : ℚ, x=a → B < a.den)
    (l : M ≤ B+q) : TwoValues x r M := by
  by_cases h : Irrational x
  · exact g.criterion.mp h M
  obtain ⟨a,e⟩ := exists_rat_of_not_irrational h
  exact (g.first_excess e).1 M (lt_of_le_of_lt l (Nat.add_lt_add_right (d a e) q))

theorem pinned_range {M : ℕ} (h : M ≤ 2^40989+targetReturn) : TwoValues total delta M :=
  below_denominator pinned_critical denominator_pinned h

end Return251
#print axioms Return251.pinned_critical
#print axioms Return251.standard_critical
#print axioms Return251.pinned_two_iff
#print axioms Return251.pinned_first
#print axioms Return251.below_denominator
#print axioms Return251.pinned_range
