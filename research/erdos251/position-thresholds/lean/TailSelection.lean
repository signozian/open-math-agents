import CirclePhase

/-!
A product of nearly constant phases can be shortened by keeping
subsets whose index sum fits a budget. Every retained summand then
depends on few positions. The error is uniform at all inputs.
-/
noncomputable section
namespace Bridge251
open Finset

theorem triangular (B : Finset ℕ) (hp : ∀ i ∈ B, 0 < i) :
    B.card * (B.card + 1) ≤ 2 * ∑ i ∈ B, i := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : B.Nonempty
    · let b := B.max' h
      have hb : b ∈ B := B.max'_mem h
      have bound : B.card ≤ b := by
        have sub : B ⊆ Icc 1 b := fun i hi => mem_Icc.mpr ⟨hp i hi,B.le_max' _ hi⟩
        simpa [Nat.card_Icc] using card_le_card sub
      have prev := ih _ (erase_ssubset hb) (fun i hi => hp i (mem_of_mem_erase hi))
      have e := card_erase_add_one hb
      have f := sum_erase_add B (fun i => i) hb
      rw [← e,← f]
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp h]

def kept (S : Finset ℕ) (K : ℕ) :=
  S.powerset.filter (fun B => (∑ i ∈ B, i) ≤ K)

def trim (S : Finset ℕ) (K : ℕ) (f : ℕ → ℂ) :=
  ∑ B ∈ kept S K, ∏ i ∈ B, f i

theorem few (S : Finset ℕ) (K : ℕ) (hp : ∀ i ∈ S, 0 < i) (B : Finset ℕ)
    (hb : B ∈ kept S K) : B.card^2 ≤ 2*K := by
  obtain ⟨sub,h⟩ := mem_filter.mp hb
  have tri := triangular B (fun i hi => hp i (mem_powerset.mp sub hi))
  nlinarith

theorem trim_bound (S : Finset ℕ) (K : ℕ) (f : ℕ → ℂ) (t : ℝ) (ht : 1 ≤ t) :
    t^(K+1)*‖(∏ i ∈ S, (1+f i)) - trim S K f‖ ≤
      ∏ i ∈ S, (1+t^i*‖f i‖) := by
  have tn : 0 ≤ t := zero_le_one.trans ht
  let rest := S.powerset.filter (fun B => ¬ (∑ i ∈ B, i) ≤ K)
  have split : (∏ i ∈ S, (1+f i)) - trim S K f =
      ∑ B ∈ rest, ∏ i ∈ B, f i := by
    rw [prod_one_add]
    rw [← sum_filter_add_sum_filter_not S.powerset (fun B => (∑ i ∈ B, i) ≤ K)]
    unfold trim kept rest
    abel
  rw [split,prod_one_add]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg tn _)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := rest)
    (filter_subset _ _) (fun _ _ _ => prod_nonneg fun _ _ => by positivity))
  apply sum_le_sum
  intro B h
  rw [norm_prod,prod_mul_distrib,prod_pow_eq_pow_sum]
  have hi := (mem_filter.mp h).2
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by omega)) (by positivity)

end Bridge251
#print axioms Bridge251.triangular
#print axioms Bridge251.few
#print axioms Bridge251.trim_bound
