import PacketCosts

/-!
The crossing of the mask count and marker spacing is controlled by
one binomial coefficient. This finite version keeps the order at the
boundary as an arbitrary natural parameter.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

structure Threshold (n j : ℕ) : Prop where
  early : 3*j ≤ n
  budget : n.choose j ≤ 2^(n-j)

variable {n L U e k j : ℕ}

theorem choose_step (a : 3*(e+1) ≤ n) :
    2*n.choose e ≤ n.choose (e+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos e)
  rw [Nat.choose_succ_right_eq,mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Threshold.lower (h : Threshold n j) (l : e ≤ j) :
    n.choose e * 2^(j-e) ≤ 2^(n-j) := by
  apply le_trans _ h.budget
  have a := h.early
  induction l using Nat.decreasingInduction with
  | self => simp
  | of_succ s t ih =>
    have w := Nat.mul_le_mul_right (2^(j-(s+1))) (choose_step (e:=s) (n:=n) (by omega))
    rw [show j-s = j-(s+1)+1 by omega,pow_succ]
    exact le_trans (le_of_eq (by ring)) (w.trans ih)

theorem small_denoms (p : 0 < L) (l : L ≤ U) (u : U ≤ 2^n)
    (v : U ≤ 2*L) (a : j ≤ k) (c : k ≤ n-j+e) :
    (support n L U (packet n L U e k)).card ≤ 5*2^(n-j) := by
  let D := (denomSet n L U e k).card
  have w : D*(4*L*2^e) ≤ 4*L*2^e+2^(2*k) := by exact_mod_cast from_markers p u e k
  have h := Nat.mul_le_mul_right (2^e) (through_denoms p u e k)
  have f : D*(2*U)*2^e ≤ D*(4*L*2^e) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have g := (h.trans f).trans w
  have z : 4*L*2^e ≤ 4*2^(n-j+k+e) := by
    rw [mul_assoc, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      ((l.trans u).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have b : 2^(2*k) ≤ 2^(n-j+k+e) := Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k*2^e by positivity)
  rw [← mul_assoc,← mul_assoc]
  apply g.trans
  apply le_trans (Nat.add_le_add z b)
  rw [pow_add,pow_add]
  exact le_of_eq (by ring)

theorem large_denoms (p : 0 < L) (u : U ≤ 2^n)
    (h : Threshold n j) (l : e ≤ j) (c : n-j+e ≤ k) :
    (support n L U (packet n L U e k)).card ≤ 2*2^(n-j) := by
  have z := Nat.mul_le_mul (from_masks n L U e k) (Nat.mul_le_mul_left 2 u)
  have a := (through_denoms p u e k).trans z
  have b := Nat.mul_le_mul_right (2*2^(n-j+e)) (h.lower l)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  apply a.trans
  calc
    _ = n.choose e * 2^(j-e) * (2*2^(n-j+e)) := by
      rw [mul_assoc,mul_left_comm (2^(j-e)) 2,← pow_add,
        show j-e+(n-j+e)=n by have := h.early; omega]
    _ ≤ _ := b
    _ ≤ 2*2^(n-j)*2^k := by
      rw [mul_left_comm,← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) c)

theorem packet_max (p : 0 < L) (l : L ≤ U) (u : U ≤ 2^n) (v : U ≤ 2*L)
    (h : Threshold n j) (a : j ≤ k) (b : e ≤ j) :
    (support n L U (packet n L U e k)).card ≤ 5*2^(n-j) := by
  rcases le_total k (n-j+e) with w|w
  · exact small_denoms p l u v a w
  exact (large_denoms p u h b w).trans (Nat.mul_le_mul_right _ (by decide))

end Interval251
#print axioms Interval251.choose_step
#print axioms Interval251.Threshold.lower
#print axioms Interval251.small_denoms
#print axioms Interval251.large_denoms
#print axioms Interval251.packet_max
