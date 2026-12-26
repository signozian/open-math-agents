import SingleOrigin

/-!
The possible limits after just one early omission form a convergent
sequence together with the full sum. Irrationality of the latter
excludes every point of the sequence from the rational grid.
-/
noncomputable section
namespace Zero251
open Finset Remote251 Erase251 Filter

def single (i : ℕ) := classicalTotal + G i / 2^i

theorem single_value (i : ℕ) : front {i} (i+1) = single i := by
  have no : ∀ j, 0 ≤ j → j < i → j ∉ ({i} : Finset ℕ) := by
    intro j _ hj
    exact fun h => hj.ne (mem_singleton.mp h)
  have l : kept {i} i = i := by
    have t := sizes {i} i
    have q : order {i} i = 0 := by simp [order]
    simpa [q] using t
  rw [jumped (mem_singleton_self i),unchanged (Nat.zero_le _) no,front_zero,l,single]

theorem single_at {n : ℕ} {A : Finset ℕ} {i : ℕ} (h : early n A = {i}) :
    front A n = single i ∧ kept A n + 1 = n := by
  have hi : i < n := (mem_filter.mp (show i ∈ early n A by simp [h])).2
  have eq : front A n = front {i} n := by
    apply before
    intro j hj
    rw [← h]
    simp only [early,mem_filter,hj,and_true]
  have none (j : ℕ) (le : i+1 ≤ j) (_ : j < n) : j ∉ ({i} : Finset ℕ) := by
    simp only [mem_singleton]
    omega
  have o : order A n = 1 := by
    change (early n A).card = 1
    rw [h,card_singleton]
  exact ⟨eq.trans ((unchanged hi none).trans (single_value i)),by simpa only [o] using sizes A n⟩

theorem every_single {d : ℕ} (hd : 0 < d) (h : Irrational classicalTotal) (i : ℕ) :
    Irrational ((d:ℝ)*single i) := by
  have e : (2:ℝ)^i*single i =
      ((2^(i+1):ℕ):ℝ)*classicalTotal - ((pre i+p i:ℕ):ℝ) := by
    rw [single,G,T,← classicalTotal_eq]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have r := (h.natCast_mul (m := (2:ℕ)^(i+1)) (by positivity)).sub_natCast (pre i+p i)
  rw [← e] at r
  have f : Irrational (((2^i:ℕ):ℝ)*single i) := by push_cast; exact r
  exact (Irrational.of_natCast_mul _ f).natCast_mul hd.ne'

theorem single_limit : Tendsto single atTop (nhds classicalTotal) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)
  have b : Tendsto (fun i : ℕ => (400:ℝ) * ((i:ℝ)^2/2^i)) atTop (nhds 0) := by
    simpa using h.const_mul 400
  have z : Tendsto (fun i : ℕ => G i / 2^i) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg (G_nonneg i) (by positivity)) ?_ b
    filter_upwards [eventually_ge_atTop 2] with i hi
    have r : (2:ℝ) ≤ i := by exact_mod_cast hi
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [G_le_poly i, r, sq_nonneg ((i:ℝ)-2)]
  unfold single
  simpa only [add_zero] using z.const_add classicalTotal

end Zero251
#print axioms Zero251.single_at
#print axioms Zero251.every_single
#print axioms Zero251.single_limit
