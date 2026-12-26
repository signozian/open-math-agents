import Remote

/-!
Binary sums of any sequence bounded rank by rank by the primes.
The quadratic estimate uses the prime growth bound in Remote.
-/
noncomputable section
namespace Semi251
open Finset

def Below (a : ℕ → ℕ) : Prop := ∀ i, a i ≤ Remote251.p i

def cap (n : ℕ) : ℝ := 17 * (((n:ℝ)+2)^2 + 2*((n:ℝ)+2) + 3)
def term (a : ℕ → ℕ) (n j : ℕ) : ℝ := (a (n+j):ℝ) / 2^(j+1)
def value (a : ℕ → ℕ) (n : ℕ) := ∑' j : ℕ, term a n j

variable {a : ℕ → ℕ}

theorem partial_bound (ha : Below a) (n k : ℕ) :
    (∑ j ∈ range k, term a n j) + cap (n+k)/2^k ≤ cap n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_assoc]
    refine le_trans (add_le_add (le_refl _) ?_) ih
    have h : (a (n+k):ℝ) ≤ 17 * (((n+k:ℕ):ℝ) + 2)^2 :=
      le_trans (Nat.cast_le.mpr (ha (n+k))) (Remote251.Prior.nth_prime_le (n+k))
    unfold term
    rw [← add_div, pow_succ, ← div_div, div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold cap
    push_cast at *
    linarith only [h]

theorem partial_le (ha : Below a) (n k : ℕ) :
    (∑ j ∈ range k, term a n j) ≤ cap n := by
  have h : 0 ≤ cap (n+k)/2^k := by unfold cap; positivity
  exact (le_add_of_nonneg_right h).trans (partial_bound ha n k)

theorem converges (ha : Below a) (n : ℕ) : Summable (term a n) :=
  summable_of_sum_range_le (c := cap n) (fun _ => by unfold term; positivity)
    (partial_le ha n)

theorem enclosed (ha : Below a) (n : ℕ) : 0 ≤ value a n ∧ value a n ≤ cap n :=
  ⟨tsum_nonneg (fun _ => by unfold term; positivity),
   Real.tsum_le_of_sum_range_le (fun _ => by unfold term; positivity) (partial_le ha n)⟩

theorem advance (ha : Below a) (n : ℕ) :
    value a (n+1) = 2 * value a n - a n := by
  have one : (fun j : ℕ => term a n (j+1)) = (fun j : ℕ => term a (n+1) j / 2) := by
    funext j
    unfold term
    rw [show n+(j+1)=n+1+j by omega, pow_succ (2:ℝ) (j+1),div_div]
  have eq := (converges ha n).tsum_eq_zero_add
  rw [one,tsum_div_const] at eq
  have z : term a n 0 = (a n:ℝ)/2 := by simp [term]
  rw [z] at eq
  unfold value
  linarith only [eq]

theorem start_eq (a : ℕ → ℕ) : value a 0 = ∑' j : ℕ, (a j:ℝ)/2^(j+1) := by
  simp [value,term]

end Semi251
#print axioms Semi251.enclosed
#print axioms Semi251.advance
