import Tent

/-!
The aggregate inequalities use only the mean bound on the retained
ranks. The same terminal error is used for both thresholds.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251
open BandLength251 (length)
open Boundary251 (multiplier positive)

def allowance (j : ℕ) := costs (width j) (multiplier j) (2^j) (2^j)
def area (j a : ℕ) := ∑ i ∈ range (2^j), tent a (2^j+i+1)
def room (j a : ℕ) := ∑ i ∈ range (2^j), slack a (2^j+i+1)
def good (j a : ℕ) := targets a (2^j) (2^j)

theorem room_lower (j a : ℕ) (hj : 32 ≤ j) :
    2*(a:ℝ)*(keep j:ℝ)-((length j:ℝ)+1) ≤ room j a := by
  have cmp (e : ℕ) : 2*(a:ℝ)-G e ≤ slack a e := by
    have le : 2*(a:ℝ) ≤ remaining a ⌊G e⌋₊+⌊G e⌋₊ := by
      unfold remaining
      exact_mod_cast (show 2*a ≤ 2*a-⌊G e⌋₊+⌊G e⌋₊ by omega)
    unfold slack
    linarith only [le,Nat.floor_le (G_pos e).le]
  have sum := sum_le_sum (s:=range (keep j)) (fun i _ => cmp (2^j+i+1))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at sum
  have sub : range (keep j) ⊆ range (2^j) := range_mono (Nat.sub_le _ _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f:=fun i => slack a (2^j+i+1)) sub (fun i _ _ => (remaining_range _ _).1))
  linarith only [sum,measured j hj]

theorem area_one (j a : ℕ) :
    room j (7*a) ≤ 7*(8*(a:ℝ)*good j (7*a) - area j (7*a) + (2:ℝ)^j) := by
  have h := sum_le_sum (s:=range (2^j)) (fun i _ => one_point a (2^j+i+1))
  rw [← Finset.mul_sum,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    sum_const,card_range,nsmul_eq_mul,mul_one] at h
  push_cast at h
  exact h

theorem area_two (j a : ℕ) :
    room j (9*a) ≤ 3*(8*(a:ℝ)*(good j (6*a)+good j (9*a)) -
        (area j (6*a)+area j (9*a)) + 2*(2:ℝ)^j) := by
  have h := sum_le_sum (s:=range (2^j)) (fun i _ => two_point a (2^j+i+1))
  rw [← Finset.mul_sum,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  rw [mul_comm (2:ℝ) ((2:ℝ)^j)]
  exact h

theorem refined_total (a k d s l : ℕ) (hs : k ≤ s) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    flags a k d s l ≤ (∑ i ∈ range l, tent a (s+i+1)) +
      2*a*(costs k d s l+1) := by
  have upper := sum_le_sum (s:=range l) (fun i _ =>
    refined_day a k d (s+i) (by omega) hd integral)
  have change :
      (∑ i ∈ range l, (potential a (s+i+1)-potential a (s+i))) =
        potential a (s+l)-potential a s := by
    simpa only [Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun i => potential a (s+i)) l
  rw [sum_add_distrib,sum_add_distrib,change,← Finset.mul_sum] at upper
  unfold flags costs
  linarith only [upper,(potential_range a s).1,(potential_range a (s+l)).2]

theorem ordinary (j a : ℕ) (hj : 32 ≤ j)
    (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    number j a (band j) ≤ area j a + 2*a*(allowance j+1) := by
  rw [all_locations]
  have fit : width j ≤ 2^j := by have := width_ok j (by omega);omega
  exact refined_total _ _ _ _ _ fit (positive j) integral

theorem restricted (j a : ℕ) (S : Finset ℕ) (hj : 32 ≤ j) (cover : Covers j S)
    (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    good j a - allowance j ≤ number j a S := by
  have fit : width j ≤ 2^j := by have := width_ok j (by omega);omega
  exact (hits_lower _ _ _ _ _ fit (positive j) integral).trans (on_subset _ _ _ cover)

#print axioms Boolean251.room_lower
#print axioms Boolean251.area_one
#print axioms Boolean251.area_two
#print axioms Boolean251.ordinary
#print axioms Boolean251.restricted
end Boolean251
