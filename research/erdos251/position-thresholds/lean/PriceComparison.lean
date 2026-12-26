import AlignedScore
import SiteFactors
import RowCharge

/-!
An inequality on finite data from the actual primes. The bound uses a
separate multiplier at each translation and charges every endpoint.
-/
noncomputable section
namespace Bridge251
open Finset Remote251 Phase251

structure Sample (d : ℕ) where
  S : Finset ℕ
  N : ℕ
  H : ℕ
  k : ℕ
  start : ℕ → ℕ
  factor : ℕ → ℕ
  cap : ℕ
  a : ℕ → ℂ
  X : ℕ → ℂ
  Y : ℕ → ℂ
  err : ℕ → ℝ
  multiplier : ∀ v ∈ S, factor v ≤ cap
  small : ∀ v ∈ S, start v + k < N
  hit : ∀ v ∈ S, v < p (start v + k) ∧ p (start v + k) ≤ v + H
  norm_a : ∀ v ∈ S, ‖a v‖ ≤ 1
  norm_X : ∀ v ∈ S, ‖X v‖ ≤ 1
  approx : ∀ v ∈ S, ‖X v * phase (d*factor v) (start v) k - Y v‖ ≤ err v

namespace Sample
variable {d : ℕ}

def value (s : Sample d) : ℝ := ∑ v ∈ s.S, score (s.a v) (s.X v) (s.Y v)

def price (s : Sample d) : ℝ :=
  (∑ v ∈ s.S, s.err v) + 2 * Real.pi * rate (d*s.cap) s.k * (s.H * budget s.N)

theorem multiple (ok : Grid d) (w : ℕ) : Grid (d*w) := by
  intro n
  obtain ⟨z,hz⟩ := ok n
  refine ⟨z*w,?_⟩
  push_cast
  rw [← hz]
  ring

theorem compare (s : Sample d) (ok : Grid d) : s.value ≤ s.price := by
  let r (v : ℕ) := s.start v + s.k
  let A := 2 * Real.pi * rate (d*s.cap) s.k
  have pos : 0 ≤ A := by unfold A rate; positivity
  have h (v : ℕ) (hv : v ∈ s.S) :
      score (s.a v) (s.X v) (s.Y v) ≤ s.err v + A * G (r v) := by
    refine (close_score _ _ _ _ _ (s.norm_a v hv) (s.norm_X v hv) (s.approx v hv)).trans ?_
    apply add_le_add_right
    refine (terminal_error _ _ _ (multiple ok _)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (G_pos _).le
    unfold A rate
    gcongr
    exact s.multiplier v hv
  have charge := row_charge s.S s.N s.H r s.small
    (fun j _ => endpoint_count s.S s.H r s.hit j)
  have up := sum_le_sum h
  rw [sum_add_distrib,← mul_sum] at up
  exact up.trans (add_le_add_right (mul_le_mul_of_nonneg_left charge pos) _)

end Sample
end Bridge251
#print axioms Bridge251.Sample.multiple
#print axioms Bridge251.Sample.compare
