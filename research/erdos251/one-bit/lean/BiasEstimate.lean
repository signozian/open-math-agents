import Sampling

/-!
The comparison is valid for every sample containing all the primes.
The normalized version uses the reference sample size 3N/2. For any
sample of size at most 3N/2 this also bounds its actual proportion.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251
open BandLength251 (length)
open Boundary251 (multiplier positive)

def normalized (j a : ℕ) (S : Finset ℕ) :=
  2*number j a S / (3*(2:ℝ)^j)

theorem algebra (N L a T W F R : ℝ)
    (room : 10000 ≤ N) (lp : 0 < L)
    (cal : a*N ≤ (117/200)*L)
    (supply : (129/1000)*N ≤ T) (small : W ≤ N/10000)
    (np : 0 ≤ W) (all : F ≤ a*(T+2*W+2)) (selected : T-W ≤ R) :
    F/L + 1/100 < 2*R/(3*N) := by
  have pos : 0 < N := by linarith
  have pos2 : 0 ≤ T+2*W+2 := by linarith
  have product := mul_le_mul_of_nonneg_right cal pos2
  have bound : F/L ≤ (117/200)*(T+2*W+2)/N := by
    rw [div_le_div_iff₀ lp pos]
    linarith only [product,mul_le_mul_of_nonneg_right all pos.le]
  refine lt_of_le_of_lt (add_le_add_left bound _) ?_
  field_simp
  linarith only [supply,small,selected,room]

theorem normalized_lower (j a : ℕ) (S : Finset ℕ) (hj : 32 ≤ j)
    (cal : Calibrated j a) (cover : Covers j S)
    (big : 150000 ≤ multiplier j) (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    proportion j a (band j)+1/100 < normalized j a S := by
  have h : 0 < (2:ℝ)^j := by positivity
  have room : (10000:ℝ) ≤ 2^j := by
    have := tail_room j hj
    exact_mod_cast (show 10000 ≤ (2:ℕ)^j by omega)
  have past : width j ≤ 2^j := by have := width_ok j (by omega);omega
  have span : 0 < (length j:ℝ) := by
    have c := BandLength251.lower_length j (by omega)
    push_cast at c
    have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    linarith only [c,mul_pos h jp]
  have low : 15/(multiplier j:ℝ) ≤ 1/10000 := by
    rw [div_le_iff₀ (by exact_mod_cast positive j)]
    linarith only [show (150000:ℝ) ≤ multiplier j by exact_mod_cast big]
  have small := (costs_low j (by omega)).trans (mul_le_mul_of_nonneg_left low h.le)
  rw [proportion,size,normalized]
  refine algebra _ _ _ _ (costs (width j) (multiplier j) (2^j) (2^j)) _ _
    room span cal.2.2 (target_supply _ _ hj cal) ?_ ?_ ?_ ?_
  · linarith only [small]
  · exact sum_nonneg fun _ _ => charge_nonnegative _ _ _
  · rw [all_locations]
    exact flags_upper _ _ _ _ _ past (positive j) integral
  · exact (hits_lower _ _ _ _ _ past (positive j) integral).trans (on_subset j a S cover)

theorem subset_lower (j a : ℕ) (S : Finset ℕ) (hj : 32 ≤ j)
    (cal : Calibrated j a) (cover : Covers j S) (size_bound : 2*S.card ≤ 3*2^j)
    (big : 150000 ≤ multiplier j) (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    proportion j a (band j)+1/100 < proportion j a S := by
  have pos : 0 < (S.card:ℝ) := by exact_mod_cast
    (lt_of_lt_of_le (by positivity) (population_lower cover))
  apply (normalized_lower j a S hj cal cover big integral).trans_le
  rw [normalized,proportion,div_le_div_iff₀ (by positivity) pos]
  have le : 2*(S.card:ℝ) ≤ 3*2^j := by exact_mod_cast size_bound
  linarith only [mul_le_mul_of_nonneg_left le (nonnegative j a S)]

#print axioms Boolean251.algebra
#print axioms Boolean251.normalized_lower
#print axioms Boolean251.subset_lower
end Boolean251
