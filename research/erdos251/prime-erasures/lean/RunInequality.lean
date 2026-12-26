import TwinGrid

/-!
An exact count of retained runs and its price under simultaneous
rationality. The last run is included even at an incomplete prefix.
-/
noncomputable section
namespace Erase251
open Remote251 Finset

theorem run_total {A : Finset ℕ} {N : ℕ} (sub : A ⊆ range N) :
    (∑ i ∈ A, ((run A i:ℝ)+1)) + run A N = N := by
  have e (i : ℕ) : (run A (i+1):ℝ) - run A i = 1 -
      (if i ∈ A then (run A i:ℝ)+1 else 0) := by
    by_cases h : i ∈ A
    · rw [run,if_pos h,if_pos h]
      push_cast
      ring
    · rw [run,if_neg h,if_neg h]
      push_cast
      ring
  have eq : (range N).filter (· ∈ A) = A := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  have h := sum_congr (s₁ := range N) rfl (fun i _ => e i)
  rw [sum_range_sub (fun i => (run A i:ℝ)),sum_sub_distrib,
    ← sum_filter,eq,sum_const,card_range,nsmul_eq_mul,run,Nat.cast_zero] at h
  linarith

theorem linear_price (r k : ℕ) :
    ((k:ℝ)+1)*2^r ≤ (r:ℝ)*2^r+2^k := by
  by_cases h : r ≤ k
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    have t : (l:ℝ)+1 ≤ 2^l := by exact_mod_cast (show l+1 ≤ 2^l from Nat.lt_two_pow_self)
    rw [Nat.cast_add,pow_add]
    linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ (2:ℝ)^r by positivity)]
  · have t : (k:ℝ)+1 ≤ r := by exact_mod_cast (show k+1 ≤ r by omega)
    exact (mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ) ≤ 2^r)).trans
      (le_add_of_nonneg_right (by positivity))

theorem joint_cost {x : ℝ} {A : Finset ℕ} {d N : ℕ} {a b : ℤ} (r : ℕ) (hd : 0 < d)
    (hx : (d:ℝ)*x = (a:ℝ)) (hs : (d:ℝ)*classicalTotal = (b:ℝ))
    (sub : A ⊆ range N) (h : T N < walk A x N) :
    ((N:ℝ)+1)*2^r ≤ ((A.card:ℝ)+1)*r*2^r + A.card + 3*d*walk A x N := by
  have v : Valid A x N := ⟨sub,h.le⟩
  have each (i : ℕ) (hi : i ∈ A) :
      ((run A i:ℝ)+1)*2^r ≤ (r:ℝ)*2^r + (1 + d*charge A x i) :=
    (linear_price r _).trans (add_le_add le_rfl (run_charge hd hx hs h (mem_range.mp (sub hi)).le))
  have agg := sum_le_sum each
  rw [← sum_mul,eq_sub_of_add_eq (run_total sub)] at agg
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at agg
  have last := (linear_price r (run A N)).trans
    (add_le_add le_rfl (run_power hd hx hs h (le_refl N)))
  have hp : 0 ≤ T N := (Nat.cast_nonneg _).trans (sub_nonneg.mp (G_nonneg N))
  unfold excess at last
  linarith only [last,agg,mul_le_mul_of_nonneg_left v.charge_le (Nat.cast_nonneg (α := ℝ) d),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hp]

end Erase251
#print axioms Erase251.run_total
#print axioms Erase251.linear_price
#print axioms Erase251.joint_cost
