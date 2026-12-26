import SquareTree

/-!
The square profile has a bounded primitive on the positive axis.
Use finite differences of this primitive to handle the full lattice
without any limiting exchange between grid points and sample sizes.
-/
noncomputable section
namespace Limit251
open Finset

def area (x : ℝ) := if x ≤ 1 then x else 4-9/(x+2)

variable {x y R : ℝ}

theorem area_range (h : 0 ≤ x) : 0 ≤ area x ∧ area x ≤ 4 := by
  unfold area
  split
  · constructor <;> linarith
  · next u =>
      have l : 9/(x+2) ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have z : 0 ≤ 9/(x+2) := by positivity
      constructor <;> linarith

theorem tail_area (l : 1 ≤ x) : area x = 4-9/(x+2) := by
  rcases l.eq_or_lt with a|a
  · rw [← a]; norm_num [area]
  · rw [area,if_neg a.not_ge]

theorem above_front (l : 1 ≤ x) (u : x ≤ y) :
    (y-x)*psi y ≤ area y - area x := by
  have a : 0 < x := by linarith
  have b : 0 < y := by linarith
  rw [tail_area l,tail_area (l.trans u),psi_tail (l.trans u)]
  field_simp
  nlinarith only [sq_nonneg (x-y)]

theorem area_gain (l : 0 ≤ x) (u : x ≤ y) :
    (y-x)*psi y ≤ area y - area x := by
  by_cases h : x ≤ 1
  · by_cases b : y ≤ 1
    · rw [psi_unit (l.trans u) b,area,if_pos b,area,if_pos h,mul_one]
    · have w := above_front (le_refl (1:ℝ)) (le_of_not_ge b)
      have m := mul_le_mul_of_nonneg_left (psi_le y) (sub_nonneg.mpr h)
      have t : area 1 = 1 := by simp [area]
      have q : area x = x := if_pos h
      linarith only [m,w,t,q]
  · exact above_front (le_of_not_ge h) u

theorem finite_grid (Rpos : 0 < R) (s : ℤ → ℝ)
    (sep : ∀ i j, i < j → 1 ≤ R * (s j - s i)) (D : Finset ℤ) :
    ∑ i ∈ D, psi (s i) ≤ 1 + 4*R := by
  have step (D : Finset ℤ) (good : ∀ i ∈ D, 0 ≤ s i) (ne : D.Nonempty) :
      ∃ j ∈ D, ∑ i ∈ D, psi (s i) ≤ 1 + R * area (s j) := by
    induction D using induction_on_max with
    | empty => simp at ne
    | insert j D top ih =>
      have no : j ∉ D := fun e => (top j e).false
      have g := good j (mem_insert_self _ _)
      refine ⟨j,mem_insert_self _ _,?_⟩
      rw [sum_insert no]
      by_cases a : D.Nonempty
      · have k : ∀ i ∈ D, 0 ≤ s i := fun i hi => good i (mem_insert_of_mem hi)
        obtain ⟨i,hi,h⟩ := ih k a
        have p := sep i j (top i hi)
        have l : s i ≤ s j := by
          by_contra e
          have b := mul_nonpos_of_nonneg_of_nonpos Rpos.le (sub_nonpos.mpr (le_of_not_ge e))
          linarith
        have c := mul_le_mul_of_nonneg_left (area_gain (k i hi) l) Rpos.le
        have v := mul_le_mul_of_nonneg_right p (psi_pos (s j))
        linarith only [h,c,v]
      · rw [not_nonempty_iff_eq_empty.mp a,sum_empty,add_zero]
        exact (psi_le _).trans (le_add_of_nonneg_right (mul_nonneg Rpos.le (area_range g).1))
  have e : (∑ i ∈ D with 0 ≤ s i, psi (s i)) = ∑ i ∈ D, psi (s i) := by
    apply sum_filter_of_ne
    intro i _ hi
    by_contra h
    exact hi (by rw [psi,if_pos (lt_of_not_ge h)])
  rw [← e]
  let T := D.filter (fun i => 0 ≤ s i)
  by_cases a : T.Nonempty
  · have k : ∀ i ∈ T, 0 ≤ s i := fun _ hi => (mem_filter.mp hi).2
    obtain ⟨j,hj,h⟩ := step T k a
    apply h.trans
    linarith only [mul_le_mul_of_nonneg_left (area_range (k j hj)).2 Rpos.le]
  · change ∑ i ∈ T, psi (s i) ≤ 1 + 4*R
    rw [not_nonempty_iff_eq_empty.mp a,sum_empty]
    positivity

end Limit251
#print axioms Limit251.area_gain
#print axioms Limit251.finite_grid
