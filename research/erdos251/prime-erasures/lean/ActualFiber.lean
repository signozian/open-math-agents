import InfinitePrefix

/-!
All entries of the finite small-gap sum are evaluated on the ordered
primes. Both versions apply to a family, with arbitrary overlap among
its members and no regularity of the deletion locations.
-/
noncomputable section
namespace Erase251
open Finset Remote251 Thin251

theorem actual_fiber (F : Finset (Finset ℕ)) (x B : ℝ)
    (N m b L : ℕ) (hl : 0 < L) (hb : 0 < B)
    (cost : budget N m b B (allowance N) ≤ (m:ℝ)*L)
    (count : ∀ A ∈ F, A.card = m)
    (realized : ∀ A ∈ F, ∃ s : Schedule, A = mask s N ∧ s.tail 0 = x) :
    F.card ≤ (4*L)^m := by
  apply shared_target F x (allowance N) B N m b L hl hb cost count
  intro A h
  obtain ⟨s,rfl,e⟩ := realized A h
  rw [← e]
  exact ⟨inside s N,actual_walk s N⟩

theorem elementary_price (N m b : ℕ) (U : ℝ)
    (h : 8*U ≤ (m:ℝ) * 2^b) :
    budget N m b (1/2) U ≤ (m:ℝ)*(2*(b:ℝ)+2) := by
  have none (i : ℕ) : rare (1/2) b i = 0 := by
    have g1 : (1:ℝ) ≤ g i := by exact_mod_cast g_pos i
    have q := band_mono (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2)
      (show (1:ℝ)/2 ≤ g i/2 by linarith)
    have base : band (1/2) (1/2) = 0 := by unfold band; norm_num
    rw [base] at q
    unfold rare lowCost
    omega
  have a : 4*U/((2:ℝ)^b*(1/2)) ≤ m := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  simp only [budget,none,Nat.cast_zero,sum_const_zero,mul_zero,add_zero]
  linarith

theorem unconditional_closed (F : Finset (Finset ℕ)) (W N m b : ℕ)
    (h : 8*allowance N ≤ (m:ℝ)*2^b)
    (loc : ∀ A ∈ F, A ⊆ range N) (count : ∀ A ∈ F, A.card = m)
    (eq : ∀ A ∈ F, closed A N = W) : F.card ≤ (4*(2*b+2))^m := by
  have cap := (mul_le_mul_of_nonneg_left (base_allowance N)
    (by norm_num : (0:ℝ) ≤ 8)).trans h
  refine closed_bound F W N m b _ (1/2) (by omega) (by norm_num) ?_ loc count eq
  push_cast
  exact elementary_price N m b _ cap

theorem unconditional_actual (F : Finset (Finset ℕ)) (x : ℝ) (N m b : ℕ)
    (h : 8*allowance N ≤ (m:ℝ)*2^b)
    (count : ∀ A ∈ F, A.card = m)
    (realized : ∀ A ∈ F, ∃ s : Schedule, A = mask s N ∧ s.tail 0 = x) :
    F.card ≤ (4*(2*b+2))^m := by
  refine actual_fiber F x (1/2) N m b _ (by omega) (by norm_num) ?_ count realized
  push_cast
  exact elementary_price N m b _ h

end Erase251
#print axioms Erase251.actual_fiber
#print axioms Erase251.unconditional_closed
#print axioms Erase251.unconditional_actual
