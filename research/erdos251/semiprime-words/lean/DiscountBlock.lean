import DiscountTail

/-!
A congruence at each rank fixes the contribution up to an integer.
The stopping rank still carries the entire infinite sum to its right.
-/
noncomputable section
namespace Semi251
variable {a : ℕ → ℕ}

theorem shift_integer (ha : Below a) (n : ℕ) :
    ∃ z : ℤ, (2:ℝ)^n * value a 0 - z = value a n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨2*z+a n, ?_⟩
    rw [advance ha,pow_succ]
    push_cast
    linear_combination 2 * hz

theorem coded (ha : Below a) (n b c : ℕ)
    (code : ∀ i < b, a (n+i) ≡ c [MOD 2^(i+1)]) :
    ∃ z : ℤ, (2:ℝ)^b * (value a n-z) = value a (n+b) - c := by
  induction b with
  | zero => exact ⟨c, by simp⟩
  | succ b ih =>
    obtain ⟨z,hz⟩ := ih (fun i hi => code i (by omega))
    obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd.mp (code b (by omega))
    have step := congrArg (fun x : ℤ => (x:ℝ)) ht
    push_cast at step
    refine ⟨z-t, ?_⟩
    rw [← Nat.add_assoc,advance ha]
    push_cast
    rw [pow_succ] at step ⊢
    linear_combination 2 * hz - step

theorem block_distance (ha : Below a) (n b : ℕ) (P D : ℝ)
    (hd : 0 ≤ D) (band : ∀ i < b, |(a (n+i):ℝ)-P| ≤ D) :
    |value a n-P| ≤ D + |value a (n+b)-P|/2^b := by
  induction b generalizing n with
  | zero => simpa using (show |value a n-P| ≤ D + |value a n-P| from le_add_of_nonneg_left hd)
  | succ b ih =>
    have start := band 0 (by omega)
    rw [Nat.add_zero] at start
    have next := ih (n+1) (fun i hi => by
      rw [show n+1+i=n+(i+1) by omega]
      exact band (i+1) (by omega))
    rw [show n+1+b=n+(b+1) by omega] at next
    have e : value a n-P = ((a n:ℝ)-P+(value a (n+1)-P))/2 := by
      rw [advance ha]
      ring
    rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ,← div_div]
    have bound := (abs_add_le ((a n:ℝ)-P) (value a (n+1)-P)).trans (add_le_add start next)
    linarith only [bound]

end Semi251
#print axioms Semi251.shift_integer
#print axioms Semi251.coded
#print axioms Semi251.block_distance
