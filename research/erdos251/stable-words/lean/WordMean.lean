import WordGroups

/-!
Select a row using its total number of primes and the sum of the group
second moments. The arithmetic estimates providing these inputs are in
the paper.
-/
noncomputable section
namespace Window251
open Finset Remote251
variable {Ω : Type*} [Fintype Ω]

theorem max_mean (w : Ω → ℝ) (y : Ω → ℕ → ℕ) (m : ℕ) (v : ℝ)
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1) (hv : 0 < v)
    (second : ∑ x, w x * ∑ j ∈ range m, (y x j:ℝ)^2 ≤ v^2) :
    ∑ x, w x*(largest (y x) m:ℝ) ≤ v := by
  have one (x : Ω) : 2*v*(w x * (largest (y x) m : ℝ)) ≤
      w x * (∑ j ∈ range m, (y x j:ℝ)^2) + w x*v^2 := by
    have q := largest_le_squares (y x) m
    have t : 2*v*(largest (y x) m:ℝ) ≤ (∑ j ∈ range m, (y x j:ℝ)^2) + v^2 := by
      nlinarith [sq_nonneg ((largest (y x) m:ℝ)-v)]
    linarith only [mul_le_mul_of_nonneg_left t (hw x)]
  have sum := Finset.sum_le_sum (s := univ) fun x _ => one x
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,mass,one_mul] at sum
  apply (mul_le_mul_iff_right₀ (show 0 < 2*v by positivity)).mp
  linarith only [second,sum]

theorem weighted_row (w : Ω → ℝ) (y : Ω → ℕ → ℕ) (m b r : ℕ) (v : ℝ)
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1) (hv : 0 < v)
    (second : ∑ x, w x * ∑ j ∈ range m, (y x j:ℝ)^2 ≤ v^2)
    (mean : ((b+m*(m*r):ℕ):ℝ)+v < ∑ x, w x*(before (y x) m:ℝ)) :
    ∃ x, 0 < w x ∧ b+largest (y x) m + m*(m*r) < before (y x) m := by
  by_contra! no
  have one (x : Ω) : w x*(before (y x) m:ℝ) ≤
      w x * ((b+m*(m*r):ℕ):ℝ) + w x*(largest (y x) m:ℝ) := by
    rcases (hw x).eq_or_lt with h | h
    · simp [← h]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ h.le
    exact_mod_cast (show before (y x) m ≤ b+m*(m*r)+largest (y x) m by
      have := no x h
      omega)
  have sum := Finset.sum_le_sum (s := univ) fun x _ => one x
  rw [Finset.sum_add_distrib,← Finset.sum_mul,mass,one_mul] at sum
  exact mean.not_ge (sum.trans (add_le_add le_rfl (max_mean w y m v hw mass hv second)))

theorem weighted_code (w : Ω → ℝ) (y : Ω → ℕ → ℕ) (n a : Ω → ℕ)
    (m b r h : ℕ) (v : ℝ) (depth : m*r < b) (hh : h < 2^r)
    (col : ∀ x, 0 < w x → Coloured (y x) (n x) m b r h (a x))
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1) (hv : 0 < v)
    (second : ∑ x, w x * ∑ j ∈ range m, (y x j:ℝ)^2 ≤ v^2)
    (mean : ((b+m*(m*r):ℕ):ℝ)+v < ∑ x, w x*(before (y x) m:ℝ)) :
    ∃ x, 0 < w x ∧ ∃ e, n x+b ≤ e ∧ e+r < n x+before (y x) m ∧ Exact e b r h ∧
      (∀ i < r, 2^b ∣ g (e+i)) ∧ 2^b ∣ word (e+r-b) b := by
  obtain ⟨x,hx,many⟩ := weighted_row w y m b r v hw mass hv second mean
  exact ⟨x,hx,fixed_word (y x) (n x) m b r h (a x) (col x hx) depth hh many⟩

end Window251
#print axioms Window251.max_mean
#print axioms Window251.weighted_row
#print axioms Window251.weighted_code
