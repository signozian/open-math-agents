import CommonMinimum

/-!
The dual inequality for reproducing all large sizes by a common grid.
Only amounts charged to the grid are priced.
-/
noncomputable section
namespace Joint251
open Finset Polynomial
open scoped Polynomial
open MarkedSieve (functional wt polynomial_summable)

def Accepts (q R : ℕ) (l : ℝ) :=
  ∀ P : ℝ[X], P.natDegree ≤ q → (∀ i ≤ R, 0 ≤ P.eval (i:ℝ)) → 0 ≤ functional l P

theorem price_bound {K R q : ℕ} {l : ℝ} (hl : 0 ≤ l) (qr : q ≤ R) (rk : R < K)
    (grid : Accepts q R l) (c : ℕ → ℝ) (P : ℕ → ℝ[X])
    (hyp : ∀ t ∈ Ioc R K, withinGrid q R c (P t)) :
    0 ≤ (∑ j ∈ range (R+1), c j * wt l j) +
      ∑ t ∈ Ioc R K, (P t).eval (t:ℝ) * wt l t := by
  have hc (j : ℕ) (hj : j ≤ R) : 0 ≤ c j := by
    obtain ⟨a,b⟩ := (hyp K (mem_Ioc.mpr ⟨rk,le_rfl⟩)).2 j hj
    exact a.trans b
  obtain ⟨Q,hQ,best⟩ := common q R qr c hc
  have zero : withinGrid q R c 0 := ⟨by simp,fun j hj => by simp [hc j hj]⟩
  have tail (n : ℕ) (hn : R < n) : Q.eval (n:ℝ) ≤ 0 := by
    simpa using best 0 zero n hn
  have good := grid Q hQ.1 (fun i hi => (hQ.2 i hi).1)
  unfold functional at good
  rw [← (polynomial_summable l Q).sum_add_tsum_nat_add (K+1)] at good
  have short : 0 ≤ ∑ j ∈ range (K+1), Q.eval (j:ℝ) * wt l j := by
    apply good.trans
    exact add_le_of_nonpos_right (tsum_nonpos fun n =>
      mul_nonpos_of_nonpos_of_nonneg (tail _ (by omega)) (by unfold wt; positivity))
  rw [← sum_range_add_sum_Ico _ (show R+1 ≤ K+1 by omega),Ico_add_one_add_one_eq_Ioc] at short
  refine short.trans (add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun t ht => ?_))
  · exact mul_le_mul_of_nonneg_right (hQ.2 j (Nat.le_of_lt_succ (mem_range.mp hj))).2
      (by unfold wt; positivity)
  · exact mul_le_mul_of_nonneg_right (best _ (hyp t ht) t (mem_Ioc.mp ht).1)
      (by unfold wt; positivity)

end Joint251
#print axioms Joint251.price_bound
