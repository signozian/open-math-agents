import CantorPrime

/-!
The exceptional rational case. If p_i is a constant times q_i - 1
on a tail, the terms telescope. The earlier ratios may be arbitrary.
-/
noncomputable section
namespace Exit251
open Remote251 Finset Filter
variable {q : ℕ → ℕ} {n : ℕ}

theorem telescope (hq : Valid q) (c : ℝ)
    (eq : ∀ i ≥ n, (p i:ℝ) = ((q i:ℝ)-1)*c) :
    tail q n = c := by
  have one (j : ℕ) : summand q n j + c / product q n (j+1) = c / product q n j := by
    have hd := prod_pos hq n j
    have hb : 0 < (q (n+j):ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (hq (n+j)))
    unfold summand
    rw [eq _ (by omega),show product q n (j+1) = product q n j * q (n+j)
      by exact prod_range_succ _ _]
    field_simp
    ring
  have partial_sum (j : ℕ) :
      (∑ i ∈ range j, summand q n i) = c - c * (1/product q n j) := by
    induction j with
    | zero => simp [product]
    | succ j ih =>
      rw [sum_range_succ,ih]
      simp only [← mul_div_assoc,mul_one]
      linarith only [one j]
  have decay : Tendsto (fun j => 1/product q n j) atTop (nhds 0) := by
    have u : Tendsto (fun j : ℕ => (1:ℝ)/2^j) atTop (nhds 0) := by
      simpa only [one_div,inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (1:ℝ)/2 < 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun j => div_nonneg zero_le_one (prod_pos hq n j).le)
      (fun j => div_le_div_of_nonneg_left zero_le_one (by positivity) (prod_ge hq n j))
  have lim := (tendsto_const_nhds (x := c)).sub (decay.const_mul c)
  have result : HasSum (summand q n) c := by
    rw [(conv hq n).hasSum_iff_tendsto_nat]
    simp only [partial_sum]
    simpa using lim
  exact result.tsum_eq

theorem backwards (hq : Valid q) (i : ℕ) (c : ℚ) (e : tail q i = (c:ℝ)) :
    ∃ x : ℚ, tail q 0 = x := by
  induction i generalizing c with
  | zero => exact ⟨c,e⟩
  | succ i ih =>
    apply ih ((c + p i)/q i)
    have pos : 0 < (q i:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hq i)
    rw [step hq] at e
    push_cast
    apply (eq_div_iff pos.ne').mpr
    linarith only [e]

theorem rational_case (hq : Valid q) (c : ℚ)
    (eq : ∀ i ≥ n, (p i:ℝ) = ((q i:ℝ)-1)*c) :
    ∃ x : ℚ, tail q 0 = x :=
  backwards hq n c (telescope hq c eq)

end Exit251
#print axioms Exit251.telescope
#print axioms Exit251.rational_case
