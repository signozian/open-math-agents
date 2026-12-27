import FourCount

/-!
One fixed length works for all base multipliers and all four
choices in the amplification step, including the last index.
-/
noncomputable section
namespace Carry251
open Remote251

def size (Q : ℕ) := 6*Q
def radix (Q : ℕ) := 2^(size Q)

structure Scale (Q a : ℕ) : Prop where
  large : 32 ≤ Q
  positive : 0 < a
  bound : a ≤ 2^(3*Q)

variable {Q a t i : ℕ}

theorem Scale.limit (h : Scale Q a) (u : t ≤ 4*2^Q) :
    a*t ≤ 4*2^(4*Q) := by
  calc
    _ ≤ 2^(3*Q)*(4*2^Q) := Nat.mul_le_mul h.bound u
    _ = 4*2^(4*Q) := by rw [show 4*Q=3*Q+Q by omega,pow_add]; ring

theorem Scale.safe (h : Scale Q a) (u : t ≤ 4*2^Q) :
    12*(a*t)*(57600*Q^2)<radix Q := by
  have q := h.large
  have p : 2764800 < 2^Q := lt_of_lt_of_le (by decide : 2764800 < 2^32)
    (Nat.pow_le_pow_right (by decide) q)
  calc
    _ ≤ 12*(4*2^(4*Q))*(57600*2^Q) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (h.limit u))
        (Nat.mul_le_mul_left _ (square_le (by omega)))
    _ = 2764800*2^(4*Q+Q) := by rw [pow_add]; ring
    _ < 2^Q*2^(4*Q+Q) := Nat.mul_lt_mul_of_pos_right p (by positivity)
    _ = radix Q := by rw [← pow_add,radix,size,show Q+(4*Q+Q)=6*Q by omega]

theorem terminal_small (q : 32 ≤ Q) (b : i ≤ 16*Q) :
    G (i+size Q) ≤ 57600*(Q:ℝ)^2 := by
  have t : ((i+size Q:ℕ):ℝ)+2 ≤ 24*(Q:ℝ) := by
    exact_mod_cast (show i+size Q+2 ≤ 24*Q by unfold size; omega)
  have v := pow_le_pow_left₀ (by positivity) t 2
  have r := (Zero251.tail_height (i+size Q)).2
  unfold G
  linarith only [r,v,Nat.cast_nonneg (α:=ℝ) (p (i+size Q))]

theorem gap_small (q : 32 ≤ Q) (b : i ≤ 16*Q) :
    g (i+size Q) ≤ 2*(57600*Q^2) := by
  have t := G_succ (i+size Q)
  have v : (g (i+size Q):ℝ) ≤ 2*(57600*(Q:ℝ)^2) := by
    linarith only [t,G_nonneg (i+size Q+1),terminal_small q b]
  exact_mod_cast v

theorem Scale.gap_precision (h : Scale Q a) (u : t ≤ 4*2^Q) (b : i ≤ 16*Q) :
    4*(a*t)*g (i+size Q) < radix Q := by
  have l := Nat.mul_le_mul_left (4*(a*t)) (gap_small h.large b)
  apply lt_of_le_of_lt _ (h.safe u)
  apply l.trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end Carry251
#print axioms Carry251.Scale.limit
#print axioms Carry251.Scale.safe
#print axioms Carry251.terminal_small
#print axioms Carry251.gap_small
#print axioms Carry251.Scale.gap_precision
