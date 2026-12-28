import ArcEndpoints

/-!
The exact count is the half-open count with the corresponding
right or left endpoint adjustment. Both formulas apply whether
the step is rational or irrational.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {q : ℕ}

theorem Critical.closed (g : Critical x r p q) (M : ℕ) :
    countZero x r M = (halfSet x r M).card + (edgeSet x r M).card := by
  have h : (Icc 1 M).filter (fun n : ℕ => inside (n*x) r) =
      halfSet x r M ∪ edgeSet x r M := by
    ext i
    simp only [halfSet,edgeSet,mem_union,mem_filter,closed_iff,g.active.le,true_and,
      and_or_left]
  have f : Disjoint (halfSet x r M) (edgeSet x r M) := by
    rw [disjoint_left]
    exact fun _ a b => g.exclusive (mem_filter.mp a).2 (mem_filter.mp b).2
  rw [countZero,h,card_union_of_disjoint f]

theorem Critical.opened (g : Critical x r p q) (M : ℕ) :
    (halfSet x r M).card = openCount x r M + (edgeSet x (-r) M).card := by
  let F := (Icc 1 M).filter (strictHit x r)
  have h : halfSet x r M = F ∪ edgeSet x (-r) M := by
    ext i
    simp only [F,halfSet,edgeSet,mem_union,mem_filter,half_iff g.active,and_or_left]
  have f : Disjoint F (edgeSet x (-r) M) := by
    rw [disjoint_left]
    exact fun _ a b => g.strict_exclusive (mem_filter.mp a).2 (mem_filter.mp b).2
  rw [h,card_union_of_disjoint f]
  rfl

theorem Critical.initial (g : Critical x r p q) : level r q = 0 := by
  rw [level,Int.floor_eq_iff]
  push_cast
  exact ⟨mul_nonneg (by positivity) g.active.le,by simpa using g.narrow⟩

theorem Critical.initial_miss (g : Critical x r p q) {m : ℕ} (u : 0 < m)
    (v : m ≤ q) : ¬ touched x r m := by
  intro f
  have d := g.positive m u f
  have w := g.level_mono (by exact_mod_cast v : (m:ℤ) ≤ q)
  rw [g.initial] at w
  exact d.not_ge w

end Return251
#print axioms Return251.Critical.closed
#print axioms Return251.Critical.opened
#print axioms Return251.Critical.initial
#print axioms Return251.Critical.initial_miss
