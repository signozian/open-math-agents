import FiniteOrders

/-!
Truncating at 2*n changes the height at n by at most cap(n)/2^n.
At rank zero the omission weight is bounded below independently of n.
-/
noncomputable section
namespace Zero251
open Finset Filter Erase251 Remote251

variable {d n : ℕ}

theorem bare_length (i : ℕ) : kept ∅ i = i := by
  simpa using kept_eq ∅ i (empty_subset _)

theorem bare_value (i : ℕ) : front ∅ i = classicalTotal :=
  (unchanged (Nat.zero_le _) (fun _ _ _ => notMem_empty _)).trans (front_zero _)

theorem against (n i : ℕ) :
    G i - base (refSum n) i = 2^i*(classicalTotal-refSum n) := by
  have a := terminal ∅ i
  rw [bare_value,expand_walk,bare_length] at a
  rw [G,base,expand_walk,bare_length]
  linarith only [a]

theorem base_le (n i : ℕ) : base (refSum n) i ≤ G i := by
  have h := (stop_cap ∅ n).1
  rw [bare_value] at h
  apply sub_nonneg.mp
  rw [against]
  exact mul_nonneg (by positivity) h

theorem sample_height (h : 4*cap n ≤ 2^n) : 1/4 ≤ base (refSum n) n := by
  have u := (stop_cap ∅ n).2
  rw [bare_value,bare_length,show radius (2*n) = radius n*radius n by rw [← radius_sum,two_mul]] at u
  have p : (cap n:ℝ)*radius n ≤ 1/4 := by
    have r : 4*(cap n:ℝ) ≤ 2^n := by exact_mod_cast h
    rw [radius,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [r]
  have a : G n - base (refSum n) n ≤ 1/4 := by
    rw [against,mul_comm,← le_div_iff₀ (by positivity : (0:ℝ)<2^n)]
    apply u.trans
    rw [← mul_assoc]
    have t := mul_le_mul_of_nonneg_right p (radius_pos n).le
    simpa only [radius,mul_one_div] using t
  have lo := G_nonneg (n+1)
  rw [G_succ] at lo
  have one : (1:ℝ) ≤ g n := by exact_mod_cast g_pos n
  linarith only [one,lo,a]

theorem first_weight (hn : 0 < n) (h : 4*cap n ≤ 2^n) :
    1/2600 ≤ weight (refSum n) {0} := by
  have p : 0 < base (refSum n) n := by linarith only [sample_height h]
  have l := base_pos p (Nat.zero_le _)
  have m := base_pos p (show 0+1 ≤ n by omega)
  have g₀ : (1:ℝ) ≤ g 0 := by exact_mod_cast g_pos 0
  have a : base (refSum n) 0 ≤ 400 := by
    apply (base_le n 0).trans
    apply (G_le_poly 0).trans
    norm_num
  have b : base (refSum n) (0+1) ≤ 900 := by
    apply (base_le n _).trans
    apply (G_le_poly _).trans
    norm_num
  rw [weight,prod_singleton,odds,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [a,b,base_step (refSum n) 0,g₀]

theorem eventual_height (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 16*d*cap n ≤ 2^n ∧ 4*cap n ≤ 2^n := by
  filter_upwards [(loss_limit d).eventually_lt_const (by norm_num : (0:ℝ)<1/8),
    eventually_gt_atTop 0] with n b p
  unfold loss radius at b
  rw [mul_one_div,div_lt_iff₀ (by positivity)] at b
  have r : (16:ℝ)*d*cap n ≤ 2^n := by linarith only [b]
  have u : 16*d*cap n ≤ 2^n := by exact_mod_cast r
  exact ⟨p,u,(Nat.mul_le_mul_right _ (by omega : 4 ≤ 16*d)).trans u⟩

end Zero251
#print axioms Zero251.sample_height
#print axioms Zero251.first_weight
#print axioms Zero251.eventual_height
