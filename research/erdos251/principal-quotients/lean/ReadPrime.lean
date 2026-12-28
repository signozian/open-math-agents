import OrderedPrimeFold

/-!
Identify the output pair of the bit fold with the unedited prime prefix.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251

theorem AtCut.evaluate {base i n x : ℕ} (s : Marks base (2^n) x)
    (h : NextPrime base i) : AtCut base i n (foldBits n x) := by
  induction n generalizing base i x with
  | zero => exact single_bit s h
  | succ n ih =>
    rw [pow_succ,Nat.mul_two] at s
    have l := ih s.low h
    have u := ih s.high l.1
    rw [foldBits]
    exact AtCut.join l u

theorem read_prime {N s n k W : ℕ} (d : N=2^n) (u : N ≤ (s+2)^2)
    (e : foldBits n (candidates N s) = (k,W)) : pre k = W := by
  subst N
  have f := AtCut.evaluate (marked_sieve u) first_prime
  rw [e] at f
  simpa only [Nat.zero_add, Nat.add_zero, pre, mul_zero] using f.2

end Principal251
#print axioms Principal251.AtCut.evaluate
#print axioms Principal251.read_prime
