import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic

/-!
A deterministic lower bound for the first short-window statistic in the
Erdős 251 reduction. Its right side is a clipped sum of ordinary gaps.
-/

namespace ResidueLower
open Finset

/-- Bounded piecewise linear potential. It agrees with the identity up to H,
then falls with slope -1 until it reaches -H. -/
def potential (H r : ℤ) := min r (max (-H) (2*H-r))

theorem potential_bounds {H r : ℤ} (h : 0 ≤ H) (hr : 0 ≤ r) :
    -H ≤ potential H r ∧ potential H r ≤ H ∧ potential H r ≤ r := by
  unfold potential
  omega

/-- One step of the folded residue recurrence. On the central range of g,
the upper estimate for min(g,H) holds with no error. -/
theorem one_step {Q H g r s : ℤ} (hH : 0 < H) (hq : 3*H < Q)
    (hg : 0 ≤ g) (hr : 0 < r) (hs : 0 < s) (hmax : s ≤ Q)
    (step : s + g ≡ 2*r [ZMOD Q]) :
    min g H ≤ r + potential H r - potential H s +
      (if Q-3*H < g then 2*H else 0) := by
  obtain ⟨hl,hu,hle⟩ := potential_bounds hH.le hs.le
  by_cases big : H ≤ r
  · have hm : 2*H ≤ r + potential H r := by unfold potential; omega
    split <;> omega
  have idr : potential H r = r := by unfold potential; omega
  rw [idr]
  split
  · omega
  · rename_i small
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp step
    rcases le_or_gt z 0 with hz' | hz'
    · rcases eq_or_lt_of_le hz' with eq | lt
      · rw [eq,mul_zero] at hz
        omega
      · have : Q*z ≤ Q*(-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        have tail : 3*H ≤ s := by omega
        have hpot : potential H s = -H := by unfold potential; omega
        omega
    · have : Q*1 ≤ Q*z := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega

/-- A whole interval. Long gaps cost at most 2H apiece, irrespective of how
many times they wrap around the modulus. -/
theorem band {Q H : ℤ} (hH : 0 < H) (hq : 3*H < Q) (g r : ℕ → ℤ)
    (hg : ∀ i, 0 ≤ g i) (hr : ∀ i, 0 < r i ∧ r i ≤ Q)
    (step : ∀ i : ℕ, r (i+1) + g i ≡ 2*r i [ZMOD Q]) (N : ℕ) :
    (∑ i ∈ range N, min (g i) H) ≤
      (∑ i ∈ range N, r i) + 2*H +
      2*H*((range N).filter (fun i => Q-3*H < g i)).card := by
  have h := Finset.sum_le_sum (s := range N) fun i _ =>
    one_step hH hq (hg i) (hr i).1 (hr (i+1)).1 (hr (i+1)).2 (step i)
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← sum_filter,
      sum_const, nsmul_eq_mul] at h
  have ht := sum_range_sub (fun i => potential H (r i)) N
  rw [sum_sub_distrib] at ht
  have a := (potential_bounds hH.le (hr 0).1.le).2.1
  have b := (potential_bounds hH.le (hr N).1.le).1
  linarith only [h,ht,a,b]

#print axioms ResidueLower.one_step
#print axioms ResidueLower.band
/-- A word uses ordinary, unscaled gaps. -/
def word (g : ℕ → ℕ) (n k : ℕ) : ℕ :=
  ∑ i ∈ range k, 2^(k-1-i) * g (n+i)

def residue (g : ℕ → ℕ) (n k : ℕ) : ℕ :=
  2^k - word g n k % 2^k

theorem word_shift (g : ℕ → ℕ) (n k : ℕ) :
    word g (n+1) k + 2^k*g n = 2*word g n k + g (n+k) := by
  have append : word g n (k+1) = 2*word g n k + g (n+k) := by
    unfold word
    rw [sum_range_succ, mul_sum]
    simp only [show k+1-1-k=0 by omega, pow_zero,one_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show k+1-1-i=(k-1-i)+1 by omega, pow_succ]
    ring
  rw [← append]
  unfold word
  rw [sum_range_succ']
  simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show k-(i+1)=k-1-i by omega, show n+1+i=n+(i+1) by omega]

theorem residue_range (g : ℕ → ℕ) (n k : ℕ) :
    (0:ℤ) < residue g n k ∧ (residue g n k:ℤ) ≤ 2^k := by
  have hp : (0:ℕ) < 2^k := by positivity
  have lo : 0 < residue g n k := Nat.sub_pos_of_lt (Nat.mod_lt _ hp)
  have hi : residue g n k ≤ 2^k := Nat.sub_le _ _
  exact_mod_cast And.intro lo hi

theorem residue_shift (g : ℕ → ℕ) (n k : ℕ) :
    (residue g (n+1) k:ℤ) + g (n+k) ≡ 2*(residue g n k:ℤ) [ZMOD (2:ℤ)^k] := by
  have h (i : ℕ) :
      (residue g i k:ℤ) + word g i k = (2:ℤ)^k * (1+((word g i k / 2^k:ℕ):ℤ)) := by
    have eq : residue g i k + word g i k = 2^k * (1+word g i k / 2^k) := by
      unfold residue
      rw [mul_add,mul_one]
      have mod := Nat.mod_lt (word g i k) (show (0:ℕ)<2^k by positivity)
      have div := Nat.mod_add_div (word g i k) (2^k)
      omega
    exact_mod_cast eq
  have ws : (word g (n+1) k:ℤ) + 2^k*g n = 2*(word g n k:ℤ) + g (n+k) := by
    exact_mod_cast word_shift g n k
  apply Int.modEq_iff_dvd.mpr
  refine ⟨2*(1+((word g n k / 2^k:ℕ):ℤ)) -
    (1+((word g (n+1) k / 2^k:ℕ):ℤ)) - (g n:ℤ), ?_⟩
  linear_combination 2*h n - h (n+1) + ws

/-- The measured sum of positive residues controls the actual clipped
prime gaps. The index of a gap is the index of its left prime. -/
theorem prime_band (N k : ℕ) (H : ℤ) (hH : 0 < H) (hQ : 3*H < (2:ℤ)^k) :
    let p := Nat.nth Nat.Prime
    let gap (i : ℕ) := p (i+1) - p i
    (∑ i ∈ range N, min (gap (N+i+k):ℤ) H) ≤
      (∑ i ∈ range N, (residue gap (N+i) k:ℤ)) + 2*H +
      2*H*((range N).filter (fun i => (2:ℤ)^k-3*H < gap (N+i+k))).card := by
  let gap (i : ℕ) := Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i
  exact band hH hQ (fun i => (gap (N+i+k):ℤ)) (fun i => (residue gap (N+i) k:ℤ))
    (fun _ => by positivity) (fun i => residue_range gap (N+i) k)
    (fun i => by simpa only [← Nat.add_assoc] using residue_shift gap (N+i) k) N

#print axioms ResidueLower.residue_shift
#print axioms ResidueLower.prime_band
end ResidueLower
