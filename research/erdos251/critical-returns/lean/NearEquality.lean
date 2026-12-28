import TwoLargeJumps

/-!
On every available initial segment that avoids exact returns, the
open count misses the circular prediction by less than two. This
statement has no dependence on the continued fraction length.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {q M L C : ℕ}

theorem LowPrice.no_zero (u : LowPrice x C L) (l : M ≤ L) :
    (edgeSet x 0 M).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro n h
  obtain ⟨b,d⟩ := mem_filter.mp h
  obtain ⟨s,t⟩ := mem_Icc.mp b
  obtain ⟨z,e⟩ := exact_iff.mp d
  exact (u n s (t.trans l)).not_fraction z e

theorem Critical.sandwich (g : Critical x r p q) (u : LowPrice x C L)
    (h : 0 < M) (k : M+q ≤ L) :
    2*r-2/M < (openCount x r M:ℝ)/M ∧ (openCount x r M:ℝ)/M < 2*r := by
  have a := (g.open_margin M).2
  rw [LowPrice.no_zero u k,Nat.cast_zero,add_zero] at a
  refine ⟨?_,g.rate_upper ⟨M,h,rfl⟩⟩
  have s := (Nat.cast_pos (α:=ℝ)).mpr h
  rw [lt_div_iff₀ s,sub_mul,div_mul_cancel₀ _ s.ne']
  linarith only [a]

theorem Critical.no_exception (g : Critical x r p q) (u : LowPrice x C L)
    (k : M ≤ L+q) : TwoValues x r M :=
  g.two (LowPrice.no_zero u (by omega))

open Remote251

theorem pinned_measured (h : PinnedCheck) {M : ℕ}
    (l : 0 < M) (k : M+targetReturn ≤ 2^depth) :
    2*delta-2/M < (openCount total delta M:ℝ)/M ∧
      (openCount total delta M:ℝ)/M < 2*delta := by
  have f : LowPrice total 18 (2^depth) := fun _ a b => (pinned_bounds h a b).1
  exact pinned_critical.sandwich f l k

end Return251
#print axioms Return251.LowPrice.no_zero
#print axioms Return251.Critical.sandwich
#print axioms Return251.Critical.no_exception
#print axioms Return251.pinned_measured
