import MeanGrid

/-!
The endpoints form a finite separated set. They need not lie on
one lattice. This version also applies after a common prefix.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def apart (F : Finset ℝ) (R : ℝ) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, i < j → 1 ≤ R*(j-i)

theorem apart.mono {F G : Finset ℝ} {R S : ℝ} (a : apart F R)
    (s : G ⊆ F) (l : R ≤ S) : apart G S :=
  fun i hi j hj v => (a i (s hi) j (s hj) v).trans
    (mul_le_mul_of_nonneg_right l (sub_nonneg.mpr v.le))

theorem separated_sum {F : Finset ℝ} {R : ℝ} (p : 0 < R) (v : ℝ → ℝ)
    (sep : ∀ i ∈ F, ∀ j ∈ F, i < j → 1 ≤ R*(v j-v i)) :
    ∑ i ∈ F, psi (v i) ≤ 1 + 4*R := by
  have step (D : Finset ℝ) (sub : D ⊆ F)
      (good : ∀ i ∈ D, 0 ≤ v i) (ne : D.Nonempty) :
      ∃ j ∈ D, ∑ i ∈ D, psi (v i) ≤ 1 + R*area (v j) := by
    induction D using induction_on_max with
    | empty => simp at ne
    | insert j D top ih =>
      have no : j ∉ D := fun e => (top j e).false
      have g := good j (mem_insert_self _ _)
      refine ⟨j,mem_insert_self _ _,?_⟩
      rw [sum_insert no]
      by_cases a : D.Nonempty
      · have k : ∀ i ∈ D, 0 ≤ v i := fun i hi => good i (mem_insert_of_mem hi)
        have b : D ⊆ F := (subset_insert j D).trans sub
        obtain ⟨i,hi,h⟩ := ih b k a
        have l := sep i (b hi) j (sub (mem_insert_self _ _)) (top i hi)
        have w : v i ≤ v j := by
          by_contra e
          have z := mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr (le_of_not_ge e))
          linarith only [z,l]
        have c := mul_le_mul_of_nonneg_left (area_gain (k i hi) w) p.le
        have d := mul_le_mul_of_nonneg_right l (psi_pos (v j))
        linarith only [h,c,d]
      · rw [not_nonempty_iff_eq_empty.mp a,sum_empty,add_zero]
        exact (psi_le _).trans (le_add_of_nonneg_right (mul_nonneg p.le (area_range g).1))
  have e : (∑ i ∈ F with 0 ≤ v i, psi (v i)) = ∑ i ∈ F, psi (v i) := by
    apply sum_filter_of_ne
    intro i _ hi
    by_contra h
    exact hi (by rw [psi,if_pos (lt_of_not_ge h)])
  rw [← e]
  let T := F.filter (fun i => 0 ≤ v i)
  by_cases a : T.Nonempty
  · have k : ∀ i ∈ T, 0 ≤ v i := fun _ hi => (mem_filter.mp hi).2
    obtain ⟨j,hj,h⟩ := step T (filter_subset _ _) k a
    apply h.trans
    linarith only [mul_le_mul_of_nonneg_left (area_range (k j hj)).2 p.le]
  · change ∑ i ∈ T, psi (v i) ≤ 1 + 4*R
    rw [not_nonempty_iff_eq_empty.mp a,sum_empty]
    positivity

end Average251
#print axioms Average251.separated_sum
