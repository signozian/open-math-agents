import PhaseContrast

/-!
Nonvanishing and explicit size estimates for the finite comparison.
Doubling the frequency removes the last factor of the response and
introduces one new factor at the first frequency.
-/
noncomputable section
namespace Phase251

theorem gain_shift (u a : ℝ) (k : ℕ) :
    gain u (2*a) (k+1) = response u a * gain u a k := by
  induction k with
  | zero => simp [gain]
  | succ k ih =>
    have e : 2*a/2^(k+1+1) = a/2^(k+1) := by rw [pow_succ]; ring
    rw [gain,e,ih,gain,mul_left_comm]

theorem gain_ne (u a : ℝ) (hu : 1 ≤ u) (k : ℕ) : gain u a k ≠ 0 := by
  induction k with
  | zero => simp [gain]
  | succ k ih =>
    rw [gain,response]
    exact mul_ne_zero (inv_ne_zero (factor_ne _ _ hu)) ih

theorem signal_lower (u a : ℝ) (hu : 1 ≤ u) (k : ℕ) (hk : 1 ≤ k) :
    (‖amp u a‖ - 2 - ‖factor u (a/2^k)‖) * ‖gain u a k‖ ≤ ‖signal u a k‖ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let c := factor u (a/2^(j+1))
  have eq : (1-c)*gain u a (j+1) = gain u a j := by
    rw [gain,response,← mul_assoc,mul_inv_cancel₀ (factor_ne u _ hu),one_mul]
  have step : ‖gain u (2*a) (j+1)‖ ≤ (1+‖c‖)*‖gain u a (j+1)‖ := by
    rw [gain_shift,norm_mul,← eq,norm_mul]
    apply (mul_le_of_le_one_left (by positivity) (response_norm _ _ hu)).trans
    exact mul_le_mul_of_nonneg_right (by simpa using norm_sub_le (1:ℂ) c) (norm_nonneg _)
  have lower : ‖amp u a‖ - 1 ≤ ‖1+amp u a‖ := by
    simpa [sub_eq_add_neg,add_comm] using norm_sub_norm_le (amp u a) (-1)
  rw [signal]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_mul]
  change (‖amp u a‖ - 2 - ‖c‖) * _ ≤ _
  linarith only [step,mul_le_mul_of_nonneg_right lower (norm_nonneg (gain u a (j+1)))]

theorem response_cost (u a : ℝ) (hu : 1 ≤ u) : ‖response u a * factor u a‖ ≤ 2 := by
  have eq : response u a * factor u a = response u a - 1 := by
    have h : response u a * (1-factor u a) = 1 := inv_mul_cancel₀ (factor_ne _ _ hu)
    linear_combination -h
  rw [eq]
  exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [response_norm u a hu])

theorem transfer_bound (u a : ℝ) (hu : 1 ≤ u) (k n h : ℕ) :
    ‖transfer u a k n h‖ ≤ 2*k := by
  induction k with
  | zero => simp [transfer]
  | succ k ih =>
    have local_norm : ‖localTest a k n h‖ = 1 := by
      rw [localTest,norm_mul,observed,rot_unit,rot_unit,one_mul]
    simp only [transfer]
    rw [mul_sub,← mul_assoc _ (factor _ _),Nat.cast_succ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul (_ * _) (localTest _ _ _ _),local_norm,mul_one]
    have cost := (mul_le_of_le_one_left (norm_nonneg (transfer u a k n h))
      (response_norm u (a/2^(k+1)) hu)).trans ih
    linarith only [cost,response_cost u (a/2^(k+1)) hu]

end Phase251
#print axioms Phase251.signal_lower
#print axioms Phase251.transfer_bound
