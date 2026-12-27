import SliceBalance

/-!
Repeat a short positive displacement until the first crossing
of the half turn. A lower bound on its size controls the number
of repetitions and therefore also the lost endpoints.
-/
noncomputable section
namespace Carry251

theorem half_crossing {x : ℝ} {n : ℕ} (u : 1 ≤ n*x) :
    ∃ k ≤ n, 1/2 ≤ k*x ∧ (k:ℝ)*x - 1/2 ≤ x := by
  classical
  have h : ∃ k : ℕ, 1/2 ≤ (k:ℝ)*x := ⟨n,by linarith only [u]⟩
  let k := Nat.find h
  have b : 1/2 ≤ (k:ℝ)*x := Nat.find_spec h
  refine ⟨k,Nat.find_min' h (by linarith only [u] : 1/2 ≤ (n:ℝ)*x),b,?_⟩
  have v : k ≠ 0 := by intro e; rw [e] at b; norm_num at b
  have p : (↑(k-1):ℝ)*x<1/2 := lt_of_not_ge (Nat.find_min h (show k-1<k by omega))
  have e : (k:ℝ)= (↑(k-1):ℝ)+1 := by exact_mod_cast (show k=k-1+1 by omega)
  rw [e]
  linarith only [p]

theorem half_step {d n M : ℕ} {x E : ℝ} {z : ℤ} (p : 0 ≤ E)
    (l : 1 ≤ (n:ℝ)*((z:ℝ)-d*x)) (u : 4*E*((z:ℝ)-d*x) ≤ 1)
    (b : 4*E*(n*d:ℕ) ≤ (M:ℝ)) : HalfStep x M E := by
  obtain ⟨k,r,h,g⟩ := half_crossing l
  have t : ((k*z:ℤ):ℝ)-((k*d:ℕ):ℝ)*x=k*((z:ℝ)-d*x) := by push_cast; ring
  refine ⟨k*d,k*z,?_⟩
  rw [t]
  refine ⟨h,(mul_le_mul_of_nonneg_left g (by positivity)).trans u,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (show ((k*d:ℕ):ℝ) ≤ ((n*d:ℕ):ℝ) by exact_mod_cast Nat.mul_le_mul_right _ r)
      (by positivity)) b

end Carry251
#print axioms Carry251.half_crossing
#print axioms Carry251.half_step
