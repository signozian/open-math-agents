import SingleSkip
import IntegerMargin

/-!
The group of masks with precisely one omission before n eventually
disappears at every fixed denominator if the original is irrational.
-/
noncomputable section
namespace Zero251
open Finset Remote251 Erase251 Filter

def loss (n d : ℕ) : ℝ := (1+2*(d:ℝ)*cap n)*radius n

theorem loss_limit (d : ℕ) : Tendsto (fun n => loss n d) atTop (nhds 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)
  let C : ℝ := 1+3200*(d:ℝ)
  have y : Tendsto (fun n : ℕ => C*((n:ℝ)^2/2^n)) atTop (nhds 0) := by
    simpa only [mul_zero] using h.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
    (radius_pos n).le) ?_ y
  filter_upwards [eventually_ge_atTop 1] with n hn
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have u : (cap n:ℝ) ≤ 1600*(n:ℝ)^2 := by
    unfold cap
    push_cast
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  unfold loss radius
  rw [mul_one_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold C
  nlinarith [sq_nonneg ((n:ℝ)-1),mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) d)]

theorem Safe.close_single {n k b d : ℕ} (s : Safe n k b d)
    {A : Finset ℕ} (ha : A ∈ sample n k d) {i : ℕ} (hi : early n A = {i}) :
    ∃ z : ℤ, |(d:ℝ)*single i - z| ≤ loss n d := by
  obtain ⟨z,hz⟩ := s.near ha
  obtain ⟨eq,len⟩ := single_at hi
  have h := front_cap (mem_sample.mp ha).1.1 (by omega : n ≤ 2*n)
  have r : radius (kept A n) = 2*radius n := by
    have e := radius_next (kept A n)
    rw [len] at e
    linarith only [e]
  rw [eq,r] at h
  have p := Zero251.monotone A (by omega : n ≤ 2*n)
  rw [eq] at p
  have e := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)
  have a := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) d)
  obtain ⟨l,u⟩ := abs_le.mp hz
  have t : 0 ≤ 2*(d:ℝ)*cap n*radius n := mul_nonneg (by positivity) (radius_pos n).le
  unfold loss
  exact ⟨z,abs_le.mpr ⟨by linarith only [l,e,radius_pos n],
    by linarith only [a,u,radius_pos n,t]⟩⟩

theorem eventually_small {d : ℕ} (hd : 0 < d) (h : Irrational classicalTotal) :
    ∀ᶠ n : ℕ in atTop, ∀ k b : ℕ, Safe n k b d →
      2*(sample n k d).card < n.choose (k-1) := by
  obtain ⟨ε,pos,sep⟩ := uniform_margin (single_limit.const_mul (d:ℝ))
    (h.natCast_mul hd.ne') (every_single hd h)
  filter_upwards [(loss_limit d).eventually_lt_const pos] with n small
  intro k b s
  apply s.small_tail
  intro A ha
  have c := card_pos.mpr (mem_sample.mp ha).2.1
  by_contra le
  have one : (early n A).card = 1 := by omega
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  obtain ⟨z,near⟩ := s.close_single ha hi
  exact small.not_ge ((sep i z).trans near)

end Zero251
#print axioms Zero251.loss_limit
#print axioms Zero251.Safe.close_single
#print axioms Zero251.eventually_small
