import AllHorizons
import ZeroPressure

/-!
The simultaneous smallness condition is equivalent to the pinned
problem. The numerical bound alone supplies only one tolerance.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

open Filter

variable {n d : ℕ}

theorem single_positive (h : 32 ≤ n) (d : ℕ) :
    0 ≤ single n d := by
  apply sum_nonneg
  intro A ha
  split
  · exact (weight_pos (prefix_pos h le_rfl) (mem_powerset.mp ha)).le
  · exact le_refl _

theorem rational_cost (hn : 32 ≤ n) (p : 0 < d)
    (hit : Hit n d ∅) : 1/(d:ℝ) ≤ average n d := by
  have v : 1 ≤ single n d := by
    unfold single
    have e := single_le_sum
      (f:=fun A => if Hit n d A then weight (refSum n) A else 0)
      (s:=(range n).powerset) (fun A ha => by
        split
        · exact (weight_pos (prefix_pos hn le_rfl) (mem_powerset.mp ha)).le
        · exact le_refl _) (mem_powerset.mpr (empty_subset _))
    simpa only [if_pos hit,weight,prod_empty] using e
  exact div_le_div_of_nonneg_right
    (v.trans (single_le_sum (s:=Icc 1 d) (f:=single n)
      (fun i _ => single_positive hn i) (mem_Icc.mpr ⟨p,le_rfl⟩)))
    (Nat.cast_nonneg _)

theorem irrational_of_uniform (test : UniformZero) : Irrational classicalTotal := by
  by_contra rat
  obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
  have p := q.den_pos
  obtain ⟨N,v⟩ := eventually_atTop.mp (eventual_height p)
  obtain ⟨n,u,t⟩ := test (1/q.den) (by positivity) (max 32 N)
  have grid : (q.den:ℝ)*classicalTotal = (q.num:ℝ) := by
    rw [eq,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  have a := (v n (by omega)).2.1
  have l : 8*q.den*cap n ≤ 2^n := by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 16))).trans a
  exact (t q.den p).not_ge (rational_cost (by omega) p (forced_empty grid l))

theorem uniform_iff : Irrational classicalTotal ↔ UniformZero :=
  ⟨uniform_of_irrational,irrational_of_uniform⟩

theorem pinned_average_iff : (type_of% @Erdos251.erdos_251) ↔ UniformZero := by
  change Irrational Remote251.total ↔ UniformZero
  constructor
  · intro h
    apply uniform_of_irrational
    rw [classicalTotal_eq]
    exact_mod_cast h.div_ratCast (q:=(2:ℚ)) (by norm_num)
  · intro h
    have r := irrational_of_uniform h
    rw [classicalTotal_eq] at r
    exact Irrational.of_div_ratCast (q:=(2:ℚ)) (by exact_mod_cast r)

end Average251
#print axioms Average251.rational_cost
#print axioms Average251.uniform_iff
#print axioms Average251.pinned_average_iff
