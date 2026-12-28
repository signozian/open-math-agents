import PrimeDeparture

/-!
An explicit logarithmic lookahead suffices. The three inputs to
the length rule are the current rank, the upper height and a
positive integer precision parameter.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Remote251

def cap (j : ℕ) := 100*(j+2)^2

def Guard (n M B R k : ℕ) := 49*R*B*M*cap (n+1+k)<2^k

def length (n B R : ℕ) := 5*(Nat.log 2 (n+B+R+256)+1) + 24

theorem gap_bound (j : ℕ) : G j ≤ (cap j:ℝ) := by
  unfold cap
  push_cast
  nlinarith only [G_le_poly j, sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]

theorem guard_length {n M B R : ℕ} (h : M ≤ B) :
    Guard n M B R (length n B R) := by
  let l := Nat.log 2 (n+B+R+256)+1
  have g : n+B+R+256 < 2^l := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have s : l < 2^l := Nat.lt_two_pow_self
  have m : n+1+length n B R+2 ≤ 7*2^l := by
    change n+1+(5*l+24)+2 ≤ _
    omega
  have r : R ≤ 2^l := by omega
  have b : B ≤ 2^l := by omega
  have t : M ≤ 2^l := h.trans b
  unfold Guard cap
  calc
    _ ≤ 49*(2^l)*(2^l)*(2^l)*(100*(7*2^l)^2) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 49 r) b) t) (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left m 2))
    _ = 240100*(2^l)^5 := by ring
    _ < 2^24*(2^l)^5 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2^length n B R := by
      change _ = 2^(5*l+24)
      rw [← pow_mul,← pow_add,mul_comm 5 l,add_comm 24]

end Parity251
#print axioms Parity251.gap_bound
#print axioms Parity251.guard_length
