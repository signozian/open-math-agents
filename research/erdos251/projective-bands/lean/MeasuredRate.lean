import BlockRate

/-!
The integer checks at the two ranges give a relative error less
than one part in 67108864. Either parity, any translated interval
and any real target are allowed. The hypotheses are separated
from the closed irrationality equivalences.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def countParity (n : ℕ) (start : ℤ) (v : ℝ) :=
  ((Ico 0 (halfLength n)).filter (fun j : ℤ =>
     ∃ z : ℤ, |(start+2*(j:ℝ))*refSum n-v-z| ≤ radius n/8)).card

def RateChecks : Prop :=
  (∀ n : ℕ, 64 ≤ n → n ≤ 2^14 → Decomposition n) ∧
  (∀ n : ℕ, 2^14 < n → n ≤ 2^24 → Precision n)

variable {n : ℕ}

theorem samples_eq (n : ℕ) (start : ℤ) (v : ℝ) :
    countParity n start v = samples n 0 (start*refSum n-v) := by
  unfold countParity samples visits
  rw [zero_add]
  congr 1
  ext j
  rw [mem_filter,mem_filter,closedArc,
    show ((start:ℝ)+2*j)*refSum n-v = j*(2*refSum n)+(start*refSum n-v) by ring]

theorem parity_estimate (p : 0 < n) (d : Decomposition n ∨ Precision n)
    (start : ℤ) (v : ℝ) :
    (2:ℝ)^26 * |8*(countParity n start v:ℝ)-height n^4| < height n^4 := by
  rw [samples_eq]
  exact d.elim (fun a => a.rate p _ _) (fun a => normalized_rate p a _ _)

theorem RateChecks.uniform (g : RateChecks) (l : 64 ≤ n) (h : n ≤ 2^24)
    (start : ℤ) (v : ℝ) :
    (2:ℝ)^26 * |8*(countParity n start v:ℝ)-height n^4| < height n^4 := by
  apply parity_estimate (by omega)
  exact (le_or_gt n (2^14)).imp (g.1 n l) (fun a => g.2 n a h)

theorem RateChecks.both (g : RateChecks) (l : 64 ≤ n) (h : n ≤ 2^24)
    (start : ℤ) (v : ℝ) :
    (2:ℝ)^26 * |4*((countParity n start v:ℝ)+countParity n (start+1) v)-height n^4| <
      height n^4 := by
  have u := g.uniform l h start v
  have w := g.uniform l h (start+1) v
  have t := abs_add_le (8*(countParity n start v:ℝ)-height n^4)
    (8*(countParity n (start+1) v:ℝ)-height n^4)
  rw [show 8*(countParity n start v:ℝ)-height n^4+(8*(countParity n (start+1) v:ℝ)-height n^4)=
    2*(4*((countParity n start v:ℝ)+countParity n (start+1) v)-height n^4) by ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at t
  linarith only [t,u,w]

end Projective251
#print axioms Projective251.samples_eq
#print axioms Projective251.parity_estimate
#print axioms Projective251.RateChecks.uniform
#print axioms Projective251.RateChecks.both
