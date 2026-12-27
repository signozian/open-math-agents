import SteepOmissions

/-!
A long enough interval contains many retained labels, with explicit
constants. No distribution estimate for the gaps is needed.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n i j : ℕ} {A : Finset ℕ}

theorem cost_progress (h : 32 ≤ n) (a : i ≤ j) (l : j ≤ n) (A : Finset ℕ) :
    (8:ℝ)^(j-i) * base (refSum n) j * 16^kept (steep n A) i ≤
      base (refSum n) i * 16^kept (steep n A) j := by
  induction j,a using Nat.le_induction with
  | base => simp
  | succ j u ih =>
    have z := ih (Nat.le_of_succ_le l)
    rw [show j+1-i = (j-i)+1 by omega,pow_succ]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (16:ℝ)^kept (steep n A) j by positivity)
    have v := mul_le_mul_of_nonneg_left (step_price h l A)
      (show (0:ℝ) ≤ (8:ℝ)^(j-i)*16^kept (steep n A) i by positivity)
    have w := mul_le_mul_of_nonneg_right z
      (show (0:ℝ) ≤ (16:ℝ)^kept (steep n A) (j+1) by positivity)
    linarith only [v,w]

theorem budget_floor (h : 32 ≤ n) (a : i ≤ j) (l : j ≤ n)
    (s : 2*kept (steep n A) j ≤ 2*kept (steep n A) i+(j-i)) :
    (2:ℝ)^(j-i) * base (refSum n) j ≤ base (refSum n) i := by
  have b : (2:ℝ)^(j-i)*16^kept (steep n A) j ≤
      8^(j-i)*16^kept (steep n A) i := by
    rw [show (16:ℝ)=2^4 by norm_num,show (8:ℝ)=2^3 by norm_num,
      ← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (16:ℝ)^kept (steep n A) j by positivity)
  have z := mul_le_mul_of_nonneg_right b (prefix_pos h l).le
  linarith only [z,cost_progress h a l A]

theorem keep_many (h : 32 ≤ n) (l : j ≤ n) (u : 1048576+i ≤ j-i)
    (p : (paid n A).card ≤ 172032) : kept A i + 65536 ≤ kept A j := by
  have a : i ≤ j := by omega
  by_contra bad
  obtain ⟨q,r⟩ := more_kept n i A
  obtain ⟨z,s⟩ := more_kept n j A
  have w := budget_floor (A:=A) h a l (by omega)
  have d : (4:ℝ)*(100*(2*(i:ℝ)+2)^2) ≤ 2^(j-i) := by
    have t := cap_ceiling (show 32 ≤ j-i by omega)
    have v : (4:ℝ)*100*(2*((j-i:ℕ):ℝ)+2)^2 ≤ 2^(j-i) := by
      rw [mul_assoc]
      unfold cap at t
      exact_mod_cast t
    rw [← mul_assoc]
    apply le_trans _ v
    gcongr
    omega
  have x := mul_le_mul_of_nonneg_left (prefix_half h l)
    (show (0:ℝ) ≤ 2^(j-i) by positivity)
  nlinarith only [x,d,w,prefix_high n i,Nat.cast_nonneg (α:=ℝ) i]

end Average251
#print axioms Average251.cost_progress
#print axioms Average251.budget_floor
#print axioms Average251.keep_many
