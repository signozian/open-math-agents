import LiftHeights

/-!
An explicit certificate that a finite list of positions rules out every
integral doubling path with a prescribed upper bound on its last value.
Positions may be signed offsets from any common origin.
-/
namespace Joint251
open Finset

def word (e : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 2 * word e n + e n

theorem word_sum (e : ℕ → ℤ) (m : ℕ) :
    word e m = ∑ i ∈ range m, 2^(m-(i+1)) * e i := by
  induction m with
  | zero => simp [word]
  | succ m ih =>
    rw [word,ih,mul_sum,sum_range_succ,Nat.sub_self,pow_zero,one_mul]
    congr 1
    refine sum_congr rfl fun i h => ?_
    have := mem_range.mp h
    rw [show m+1-(i+1) = m-(i+1)+1 by omega,pow_succ]
    ring

theorem packet_identity (d : ℤ) (h y e u : ℕ → ℤ) (m : ℕ)
    (recurrence : ∀ i < m, h (i+1) = 2*h i - d*(y (i+1)-y i))
    (placed : ∀ i < m, y i = 2^(i+1) * u i + e i) :
    h m + d * y m + d * word e m =
      2^m * (h 0 + d*y 0 - d * ∑ i ∈ range m, u i) := by
  induction m with
  | zero => simp [word]
  | succ m ih =>
    have prev := ih (fun i hi => recurrence i (by omega)) (fun i hi => placed i (by omega))
    rw [recurrence m (by omega),word,sum_range_succ]
    have place := placed m (by omega)
    rw [pow_succ] at place ⊢
    linear_combination 2 * prev - d * place

theorem packet_exclusion (d B : ℤ) (h y e u : ℕ → ℤ) (m : ℕ)
    (recurrence : ∀ i < m, h (i+1) = 2*h i - d*(y (i+1)-y i))
    (placed : ∀ i < m, y i = 2^(i+1) * u i + e i)
    (positive : 0 < h m) (right : 0 ≤ d * (y m + word e m))
    (small : B + d * (y m + word e m) ≤ 2^m) : B ≤ h m := by
  have div := packet_identity d h y e u m recurrence placed
  have pow : 0 < (2:ℤ)^m := by positivity
  have pos : (0:ℤ) < 2^m * (h 0 + d*y 0 - d * ∑ i ∈ range m, u i) := by
    rw [← div]
    linarith
  have one : 1 ≤ h 0 + d*y 0 - d * ∑ i ∈ range m, u i :=
    Int.add_one_le_iff.mpr (pos_of_mul_pos_right pos pow.le)
  have big := le_mul_of_one_le_right pow.le one
  rw [← div] at big
  linarith

end Joint251
#print axioms Joint251.packet_identity
#print axioms Joint251.packet_exclusion
