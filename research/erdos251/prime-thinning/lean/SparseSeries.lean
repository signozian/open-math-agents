import Remote

/-!
Binary tails of an increasing subsequence of all primes. Its rank
map may omit up to half of the labels, with a harmless initial slack.
-/
noncomputable section
namespace Thin251
open Finset Remote251

structure Schedule where
  index : ℕ → ℕ
  rising : StrictMono index
  slow : ∀ n, index n ≤ 2*n+2

namespace Schedule

def label (s : Schedule) (n : ℕ) := p (s.index n)

def term (s : Schedule) (n j : ℕ) := (s.label (n+j):ℝ)/2^(j+1)

def tail (s : Schedule) (n : ℕ) := ∑' j : ℕ, s.term n j

def cover (n : ℕ) := 68*(((n:ℝ)+2)^2+2*((n:ℝ)+2)+3)

theorem bound (s : Schedule) (n : ℕ) : (s.label n:ℝ) ≤ 68*((n:ℝ)+2)^2 := by
  have h : (s.index n:ℝ) ≤ 2*(n:ℝ)+2 := by exact_mod_cast s.slow n
  apply (Prior.nth_prime_le (s.index n)).trans
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ (s.index n:ℝ)+2)
    (add_le_add_left h 2) 2
  linarith

theorem partial_cover (s : Schedule) (n k : ℕ) :
    (∑ j ∈ range k, s.term n j) + cover (n+k)/2^k ≤ cover n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_assoc]
    refine le_trans (add_le_add (le_refl _) ?_) ih
    unfold term
    rw [← add_div,pow_succ,← div_div,div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := s.bound (n+k)
    unfold cover
    push_cast at *
    linarith

theorem partial_le (s : Schedule) (n k : ℕ) :
    ∑ j ∈ range k, s.term n j ≤ cover n := by
  have h : 0 ≤ cover (n+k)/2^k := by unfold cover; positivity
  exact (le_add_of_nonneg_right h).trans (s.partial_cover n k)

theorem converges (s : Schedule) (n : ℕ) : Summable (s.term n) :=
  summable_of_sum_range_le (c := cover n) (fun _ => by unfold term; positivity)
    (s.partial_le n)

theorem enclosed (s : Schedule) (n : ℕ) : 0 ≤ s.tail n ∧ s.tail n ≤ cover n :=
  ⟨tsum_nonneg (fun _ => by unfold term; positivity),
   Real.tsum_le_of_sum_range_le (fun _ => by unfold term; positivity) (s.partial_le n)⟩

theorem advance (s : Schedule) (n : ℕ) :
    s.tail (n+1) = 2*s.tail n - s.label n := by
  have one : (fun j : ℕ => s.term n (j+1)) = (fun j : ℕ => s.term (n+1) j / 2) := by
    funext j
    unfold term
    rw [show n+(j+1)=n+1+j by omega, pow_succ (2:ℝ) (j+1),div_div]
  have eq := (s.converges n).tsum_eq_zero_add
  rw [one,tsum_div_const] at eq
  have z : s.term n 0 = (s.label n:ℝ)/2 := by simp [term]
  rw [z] at eq
  unfold tail
  linarith only [eq]

end Schedule
end Thin251
#print axioms Thin251.Schedule.bound
#print axioms Thin251.Schedule.converges
#print axioms Thin251.Schedule.enclosed
#print axioms Thin251.Schedule.advance
