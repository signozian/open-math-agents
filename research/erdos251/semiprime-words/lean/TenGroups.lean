import Mathlib.Tactic

/-!
Two distinct large counts out of ten, on a row with good continuation.
Only the moments of the individual counts are used.
-/
noncomputable section
namespace Semi251
open Finset

def score (x : ℝ) := 8/25*(x-1/5) - 16/625*x^2

theorem score_bound (x : ℝ) : score x ≤ 1 := by
  unfold score
  linarith only [sq_nonneg (4*x-25)]

theorem score_small (x : ℝ) (h : x < 1/5) : score x ≤ 0 := by
  unfold score
  linarith only [sq_nonneg x,h]

theorem two_large (z : ℕ → ℝ) (h : 1 < ∑ j ∈ range 10, score (z j)) :
    ∃ i < 10, ∃ j < 10, i < j ∧ 1/5 ≤ z i ∧ 1/5 ≤ z j := by
  obtain ⟨i,hi,hzi⟩ : ∃ i ∈ range 10, 1/5 ≤ z i := by
    by_contra! small
    have u := sum_nonpos (s := range 10) fun i hi => score_small (z i) (small i hi)
    linarith only [h,u]
  obtain ⟨j,hj,hzj⟩ : ∃ j ∈ (range 10).erase i, 1/5 ≤ z j := by
    by_contra! small
    have u := sum_nonpos (s := (range 10).erase i) fun j hj => score_small (z j) (small j hj)
    rw [← sum_erase_add _ _ hi] at h
    linarith only [h,u,score_bound (z i)]
  obtain ⟨ne,hm⟩ := mem_erase.mp hj
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨j,mem_range.mp hm,i,mem_range.mp hi,lt,hzj,hzi⟩
  · exact ⟨i,mem_range.mp hi,j,mem_range.mp hm,gt,hzi,hzj⟩

variable {Ω : Type*} [Fintype Ω]

theorem one_mean (w z : Ω → ℝ) (mass : ∑ x, w x = 1)
    (mean : ∑ x, w x * z x = 1)
    (sec : ∑ x, w x * (z x)^2 ≤ 5) :
    16/125 ≤ ∑ x, w x * score (z x) := by
  have e (x : Ω) : w x * score (z x) =
      8/25*(w x*z x) - 8/125*w x - 16/625*(w x*(z x)^2) := by unfold score; ring
  simp_rw [e]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,mean,mass]
  linarith only [sec]

theorem row_sum (w : Ω → ℝ) (z : Ω → ℕ → ℝ) (mass : ∑ x, w x = 1)
    (mean : ∀ j < 10, ∑ x, w x * z x j = 1)
    (sec : ∀ j < 10, ∑ x, w x * (z x j)^2 ≤ 5) :
    32/25 ≤ ∑ x, w x * ∑ j ∈ range 10, score (z x j) := by
  have many := sum_le_sum (s := range 10) fun j hj =>
    one_mean w (fun x => z x j) mass (mean j (mem_range.mp hj)) (sec j (mem_range.mp hj))
  rw [sum_comm (s := range 10)] at many
  norm_num [sum_const] at many
  simpa only [mul_sum] using many

theorem ten_groups (w : Ω → ℝ) (z : Ω → ℕ → ℝ) (bad : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (mean : ∀ j < 10, ∑ x, w x * z x j = 1)
    (sec : ∀ j < 10, ∑ x, w x * (z x j)^2 ≤ 5)
    (hbad : ∀ x, 0 ≤ bad x) (cost : ∑ x, w x * bad x ≤ 1/50) :
    ∃ x, 0 < w x ∧ bad x < 1 ∧
      ∃ i < 10, ∃ j < 10, i < j ∧ 1/5 ≤ z x i ∧ 1/5 ≤ z x j := by
  obtain ⟨x,hx,high⟩ : ∃ x, 0 < w x ∧
      1 + 10*bad x < ∑ j ∈ range 10, score (z x j) := by
    by_contra! no
    have point (x : Ω) :
        w x * (∑ j ∈ range 10, score (z x j)) ≤ w x + 10*(w x * bad x) := by
      rcases (hw x).eq_or_lt with eq|pos
      · simp [← eq]
      linarith only [mul_le_mul_of_nonneg_left (no x pos) pos.le]
    have top := sum_le_sum (s := univ) fun x _ => point x
    rw [sum_add_distrib,← mul_sum,mass] at top
    linarith only [top,cost,row_sum w z mass mean sec]
  have lim : (∑ j ∈ range 10, score (z x j)) ≤ 10 := by
    have v := sum_le_sum (s := range 10) fun j _ => score_bound (z x j)
    simpa using v
  exact ⟨x,hx,by linarith only [high,lim],two_large (z x) (by linarith only [high,hbad x])⟩

end Semi251
#print axioms Semi251.ten_groups
