import ManyKeeps

/-!
Uniform polynomial control of the edited suffix at a low input
cut. The assertion does not grow with the final observation length.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n i j : ℕ} {A : Finset ℕ} {x : ℝ}

theorem walk_segment (x : ℝ) (A : Finset ℕ) (a : i ≤ j) :
    (2:ℝ)^kept A j * (walk A x i - p j) ≤
    2^kept A i * (walk A x j - p j) := by
  have step (k : ℕ) (l : i ≤ k) (u : k ≤ j) :
      (2:ℝ)^kept A k * (walk A x i - p j) ≤
      2^kept A i * (walk A x k - p j) := by
    induction k,l using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      have b := ih (by omega)
      by_cases t : k ∈ A
      · simpa only [kept,walk,if_pos t] using b
      · have z : (p k:ℝ) ≤ p j := by exact_mod_cast p_strictMono.monotone (show k ≤ j by omega)
        have w := mul_le_mul_of_nonneg_left z
          (show (0:ℝ) ≤ (2:ℝ)^kept A i by positivity)
        rw [kept,if_neg t,walk,if_neg t,pow_succ]
        linarith only [b,w]
  exact step j a le_rfl

theorem four_keeps (h : i ≤ j) (a : kept A i + 4 ≤ kept A j)
    (p : 0 ≤ walk A x j) :
    walk A x i ≤ (Remote251.p j:ℝ) + walk A x j/16 := by
  by_cases t : walk A x i - Remote251.p j ≤ 0
  · linarith only [t,p]
  have l := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) a
  rw [pow_add] at l
  have y := mul_le_mul_of_nonneg_right l (le_of_not_ge t)
  have z := y.trans (walk_segment x A h)
  have k := le_of_mul_le_mul_left (by rw [← mul_assoc]; exact z :
    (2:ℝ)^kept A i * (2^4 * (walk A x i - Remote251.p j)) ≤
      2^kept A i * (walk A x j - Remote251.p j)) (by positivity)
  linarith only [k,Nat.cast_nonneg (α:=ℝ) (Remote251.p j)]

def horizon (i : ℕ) : ℝ := 1000*((i:ℝ)+1048576)^2

theorem suffix_bound (h : 32 ≤ n) (b : (paid n A).card ≤ 172032)
    (l : i ≤ n) : walk A (truncated A (2*n)) i ≤ horizon i := by
  suffices step : ∀ k t : ℕ, t ≤ n → n-t = k →
      walk A (truncated A (2*n)) t ≤ horizon t from step _ _ l rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t ht eq
    let u := 2*t+1048576
    have pos := Nat.cast_nonneg (α:=ℝ) t
    by_cases e : u ≤ n
    · have v : kept A t + 4 ≤ kept A u := by
        have w := keep_many h e (show 1048576+t ≤ u-t by unfold u;omega) b
        omega
      have r := ih (n-u) (by unfold u at *;omega) u e rfl
      have a := four_keeps (show t ≤ u by unfold u; omega) v
        (cut_bounds (show u ≤ 2*n by omega) (A:=A)).1
      have y : (p u:ℝ) ≤ 17*((u:ℝ)+2)^2 := Prior.nth_prime_le u
      unfold horizon at r ⊢
      unfold u at r y a
      push_cast at r y
      nlinarith only [a,r,y,pos]
    · have a := (cut_bounds (A:=A) (show t ≤ 2*n by omega)).2
      have y : (p (2*n-1):ℝ) ≤ 17*((↑(2*n-1):ℝ)+2)^2 := Prior.nth_prime_le _
      have v : (↑(2*n-1):ℝ) ≤ 4*(t:ℝ)+2097152 := by
        exact_mod_cast (show 2*n-1 ≤ 4*t+2097152 by unfold u at e; omega)
      unfold horizon
      have w := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (↑(2*n-1):ℝ)+2)
        (add_le_add_left v 2) 2
      nlinarith only [a,y,w,pos]

end Average251
#print axioms Average251.walk_segment
#print axioms Average251.four_keeps
#print axioms Average251.suffix_bound
