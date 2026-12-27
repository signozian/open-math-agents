import LinearCharge

/-!
A family having t keeps at input i is charged to its distinct
prefixes, each with a terminal factor depending only on i.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n i t : ℕ} {F : Finset (Finset ℕ)} {C : Finset ℝ} {E A : Finset ℕ}

theorem per_prefix (h : 32 ≤ n) (l : i ≤ n)
    (sep : apart C (2^t)) (inside : Fits n F C)
    (he : E ⊆ range i) (k : kept E i = t) :
    (∑ A ∈ F with A ∩ range i = E, weight (refSum n) A) ≤
      weight (refSum n) E * (1+400*((i:ℝ)+2)^2) := by
  have p := prefix_pos h le_rfl
  let U := (range n).powerset.filter fun A => A ∩ range i = E
  have s : (F.filter fun A => A ∩ range i = E) ⊆ U := by
    intro A a
    obtain ⟨u,r⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_powerset.mpr (inside A u).1,r⟩
  apply (cover_weight (f:=weight (refSum n)) (C:=C) (finite_half h) s
    (fun A a => (weight_pos p (mem_powerset.mp (mem_filter.mp a).1)).le)
    (fun A a => inside A (mem_filter.mp a).1)).trans
  have q := start_total (prefix_pos h l) (by positivity) sep E
  rw [k,mul_div_cancel_left₀ _ (by positivity)] at q
  have b := q.trans (show 1+4*base (refSum n) i ≤ 1+400*((i:ℝ)+2)^2 by
    linarith only [prefix_high n i])
  apply le_trans _ (mul_le_mul_of_nonneg_left b (weight_pos (prefix_pos h l) he).le)
  rw [mul_sum]
  exact sum_le_sum fun c _ => old_branch p l he (c+radius n/4)

theorem kept_inter (A : Finset ℕ) (i : ℕ) : kept (A ∩ range i) i = kept A i := by
  have a := size_eq A i
  rw [kept_eq _ _ inter_subset_right,inter_comm]
  omega

def roots (i t : ℕ) := (range i).powerset.filter fun E => kept E i = t

theorem kept_family (h : 32 ≤ n) (l : i ≤ n)
    (sep : apart C (2^t)) (inside : Fits n F C) :
    (∑ A ∈ F with kept A i = t, weight (refSum n) A) ≤
      (∑ E ∈ roots i t, weight (refSum n) E) * (1+400*((i:ℝ)+2)^2) := by
  let V := F.filter (fun A => kept A i = t)
  have a (A : Finset ℕ) (ha : A ∈ V) : A ∩ range i ∈ roots i t := by
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      (kept_inter A i).trans (mem_filter.mp ha).2⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun A => A ∩ range i) a, sum_mul]
  apply sum_le_sum
  intro E he
  obtain ⟨u,k⟩ := mem_filter.mp he
  exact per_prefix h l sep (F:=V)
    (fun A ha => inside A (mem_filter.mp ha).1) (mem_powerset.mp u) k

end Average251
#print axioms Average251.per_prefix
#print axioms Average251.kept_inter
#print axioms Average251.kept_family
