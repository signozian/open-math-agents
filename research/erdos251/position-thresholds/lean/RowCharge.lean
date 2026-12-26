import Hybrid

/-!
Overlapping translations may repeat a prime. The total endpoint
error is controlled by the span and a fiber cardinality bound.
-/
noncomputable section
namespace Bridge251
open Finset Remote251

def budget (N : ℕ) : ℝ :=
  (p (N+N):ℝ) + 100*((p (N+N):ℝ)+8)^2/2^N

theorem prefix_bound (N : ℕ) : (∑ j ∈ range N, G j) ≤ budget N := by
  let f (i : ℕ) := (p i:ℝ) + G i
  have step (i : ℕ) : G i = f (i+1) - f i := by
    unfold f
    rw [G_succ,g,Nat.cast_sub (p_strictMono.monotone (Nat.le_succ _))]
    ring
  simp_rw [step]
  rw [sum_range_sub]
  have h := Hybrid251.one_span N N
  have tail := div_le_div_of_nonneg_right (terminal_bound (N+N)) (by positivity : (0:ℝ) ≤ 2^N)
  have inc : (p N:ℝ) ≤ p (N+N) := by
    exact_mod_cast p_strictMono.monotone (by omega : N ≤ N+N)
  unfold f budget
  linarith only [h,tail,inc,G_pos 0,Nat.cast_nonneg (α := ℝ) (p 0)]

theorem row_charge {ι : Type*} (S : Finset ι) (N H : ℕ) (rank : ι → ℕ)
    (small : ∀ i ∈ S, rank i < N)
    (few : ∀ j < N, (S.filter (fun i => rank i = j)).card ≤ H) :
    (∑ i ∈ S, G (rank i)) ≤ (H:ℝ) * budget N := by
  have maps : ∀ i ∈ S, rank i ∈ range N := fun i hi => mem_range.mpr (small i hi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prefix_bound N) (Nat.cast_nonneg H))
  rw [← sum_fiberwise_of_maps_to maps,mul_sum]
  apply sum_le_sum
  intro j hj
  have e : (∑ i ∈ S with rank i = j, G (rank i)) =
      (∑ _i ∈ S with rank _i = j, G j) :=
    sum_congr rfl (fun _ h => congrArg G (mem_filter.mp h).2)
  rw [e,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (G_pos j).le
  exact_mod_cast few j (mem_range.mp hj)

theorem endpoint_count (S : Finset ℕ) (H : ℕ) (rank : ℕ → ℕ)
    (hit : ∀ v ∈ S, v < p (rank v) ∧ p (rank v) ≤ v+H) (j : ℕ) :
    (S.filter (fun v => rank v = j)).card ≤ H := by
  have sub : S.filter (fun v => rank v = j) ⊆ Ico (p j - H) (p j) := by
    intro v hv
    obtain ⟨h,e⟩ := mem_filter.mp hv
    have hh := hit v h
    rw [e] at hh
    exact mem_Ico.mpr ⟨by omega,hh.1⟩
  refine (card_le_card sub).trans ?_
  rw [Nat.card_Ico]
  omega

end Bridge251
#print axioms Bridge251.prefix_bound
#print axioms Bridge251.row_charge
#print axioms Bridge251.endpoint_count
