import FareyTime

/-!
At a hit in the nonnegative half of a critical arc, the last
level is occupied. The open count has an exact formula, with one
term from the signed error and one from the exact period.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p z : ℤ} {q M : ℕ} {a : ℚ}

theorem Critical.late (g : Critical x r p q) (h : 0 < M) (f : strictHit x r M) :
    q < M := lt_of_not_ge (fun y => g.initial_miss h y
      ((half_iff g.active).mpr (Or.inl f)))

theorem Critical.positive_time (g : Critical x r p q) (s : 0 < M)
    (l : 0 ≤ M*x-z) (u : (M:ℝ)*x-z < r) :
    2*M*r = (openCount x r M:ℝ)+(edgeSet x 0 (M+q)).card+
        2*(q:ℝ)*(M*x-z) := by
  have b : between x r M z := by
    rw [between,Int.cast_natCast]
    exact ⟨(neg_nonpos.mpr g.active.le).trans l,u⟩
  have h : touched x r M := ⟨z,b⟩
  have f := g.complete s le_rfl h rfl
  rw [g.opened,g.lower_count] at f
  have t := g.level_eq b
  rw [Int.cast_natCast,if_neg (not_lt.mpr l),add_zero] at t
  have v := g.shear M z
  rw [Int.cast_natCast] at v
  have y := congrArg (Int.cast (R:=ℝ)) t
  have e : (0:ℤ) ≤ level r M := (g.positive M s h).le
  have k := congrArg (Nat.cast (R:=ℝ)) f
  rw [number,← Int.cast_natCast (R:=ℝ) (level r M).toNat,Int.toNat_of_nonneg e] at k
  push_cast at y k
  linarith only [y,v,k]

theorem Critical.positive_period (g : Critical x r p q) (e : x=a)
    (s : 0 < M) (l : 0 ≤ M*x-z) (u : (M:ℝ)*x-z < r) :
    2*M*r = (openCount x r M:ℝ)+((M+q)/a.den:ℕ)+2*(q:ℝ)*(M*x-z) := by
  rw [g.positive_time s l u,rational_count e]

theorem add_point (g : Critical x r p q) (f : strictHit x r (M+q)) :
    openCount x r M + 1 ≤ openCount x r (M+q) := by
  let A := (Icc 1 M).filter (strictHit x r)
  have k := g.pos
  have u : M+q ∉ A := fun h => by have := (mem_Icc.mp (mem_filter.mp h).1).2;omega
  have d : insert (M+q) A ⊆ (Icc 1 (M+q)).filter (strictHit x r) := by
    intro i h
    rcases mem_insert.mp h with t|t
    · subst i
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,f⟩
    obtain ⟨j,a⟩ := mem_filter.mp t
    obtain ⟨l,v⟩ := mem_Icc.mp j
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,by omega⟩,a⟩
  have c := card_le_card d
  rw [card_insert_of_notMem u] at c
  exact c

end Return251
#print axioms Return251.Critical.late
#print axioms Return251.Critical.positive_time
#print axioms Return251.Critical.positive_period
#print axioms Return251.add_point
