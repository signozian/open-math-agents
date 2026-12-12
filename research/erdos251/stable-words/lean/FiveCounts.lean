import Crossing

/-!
Select two groups with large counts using only separate first moments
and separate upper bounds for the second moments. The group scales need
not agree.
-/
noncomputable section
namespace Window251
open Finset
variable {Ω : Type*} [Fintype Ω]

def hit (z : ℝ) : ℝ := if 1/25 ≤ z then 1 else 0
def count (z : ℕ → ℝ) := ∑ j ∈ range 5, hit (z j)

theorem minorant (z : ℝ) :
    42/100 * (z-1/25) - 441/10000*z^2 ≤ hit z := by
  unfold hit
  split
  · nlinarith [sq_nonneg (21*z-100)]
  · nlinarith [sq_nonneg z]

theorem hit_mass (w z : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (avg : ∑ x, w x * z x = 1)
    (moment : ∑ x, w x * (z x)^2 ≤ 447/100) :
    206/1000 ≤ ∑ x, w x * hit (z x) := by
  have one (x : Ω) : 42/100 * (w x*z x-w x*(1/25)) -
      441/10000 * (w x*(z x)^2) ≤ w x * hit (z x) := by
    linarith only [mul_le_mul_of_nonneg_left (minorant (z x)) (hw x)]
  have sum := Finset.sum_le_sum (s := univ) fun x _ => one x
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul,avg,mass] at sum
  linarith only [sum,moment]

theorem two_groups (w : Ω → ℝ) (z : Ω → ℕ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (avg : ∀ j < 5, ∑ x, w x * z x j = 1)
    (moment : ∀ j < 5, ∑ x, w x * (z x j)^2 ≤ 447/100) :
    ∃ x, 0 < w x ∧ ∃ i < 5, ∃ j < 5, i < j ∧ 1/25 ≤ z x i ∧ 1/25 ≤ z x j := by
  have total : 103/100 ≤ ∑ x, w x*count (z x) := by
    have e := Finset.sum_le_sum (s := range 5) (fun j hj =>
      hit_mass w (fun x => z x j) hw mass (avg j (mem_range.mp hj))
        (moment j (mem_range.mp hj)))
    rw [Finset.sum_comm (s := range 5)] at e
    norm_num [Finset.sum_const] at e
    simpa only [count, Finset.mul_sum] using e
  by_contra! no
  have bound (x : Ω) : w x * count (z x) ≤ w x := by
    rcases (hw x).eq_or_lt with h | h
    · simp [← h]
    apply mul_le_of_le_one_right h.le
    have hn := no x h
    by_cases ex : ∃ i < 5, 1/25 ≤ z x i
    · obtain ⟨i,hi,yes⟩ := ex
      have unique (j : ℕ) (hj : j ∈ range 5) (ne : j ≠ i) : hit (z x j) = 0 := by
        have hj' := mem_range.mp hj
        have bad : ¬ 1/25 ≤ z x j := by
          intro h'
          rcases lt_or_gt_of_ne ne with a | a
          · exact (hn j hj' i hi a h').not_ge yes
          · exact (hn i hi j hj' a yes).not_ge h'
        rw [hit,if_neg bad]
      unfold count
      rw [Finset.sum_eq_single_of_mem i (mem_range.mpr hi) unique]
      rw [hit,if_pos yes]
    · push Not at ex
      have zero (i : ℕ) (hi : i ∈ range 5) : hit (z x i) = 0 := by
        rw [hit,if_neg (ex i (mem_range.mp hi)).not_ge]
      rw [count, Finset.sum_eq_zero zero]
      norm_num
  have up := (Finset.sum_le_sum (s := univ) fun x _ => bound x).trans_eq mass
  linarith only [up,total]

end Window251
#print axioms Window251.minorant
#print axioms Window251.hit_mass
#print axioms Window251.two_groups
