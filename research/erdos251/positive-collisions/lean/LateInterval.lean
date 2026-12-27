import UnequalWords

/-!
A scale set by the largest prime in the sample. In this section
the separation of the two ranks can be up to one sixty-fourth of n.
-/
noncomputable section
namespace Collision251
open Remote251

def power (n : ℕ) := (n*p n).log2-10

theorem index_pos (n : ℕ) : 0 < p n := (Nat.prime_nth_prime n).pos

theorem size_interval {n : ℕ} (v : 1024 ≤ n) :
    512*(2:ℝ)^(power n+1) ≤ n*(p n:ℝ) ∧
      (n:ℝ)*p n < 1024*2^(power n+1) := by
  have h := v.trans (Nat.le_mul_of_pos_right n (index_pos n))
  have g : 10 ≤ (n*p n).log2 :=
    (Nat.le_log2 (by omega : n*p n≠0)).mpr (by norm_num; exact h)
  have l : (n*p n).log2 = power n+1+9 := by unfold power; omega
  have a := Nat.log2_self_le (by omega : n*p n ≠ 0)
  have b := Nat.lt_log2_self (n:=n*p n)
  rw [l,pow_add] at a
  rw [l,show power n+1+9+1=power n+1+10 by omega,pow_add] at b
  constructor
  · exact_mod_cast (show 512*2^(power n+1) ≤ n*p n by omega)
  · exact_mod_cast (show n*p n < 1024*2^(power n+1) by omega)

structure CloseRanks (n i j : ℕ) : Prop where
  upper : max i j = n
  separation : i ≠ j
  left : 63*n ≤ 64*i
  right : 63*n ≤ 64*j

def GoodWord (n i j k : ℕ) :=
  6*(p n:ℤ) ≤ 5*residue i j k ∧ 10*residue i j k ≤ 21*(p n:ℤ)

def ThreeTest (n : ℕ) := ∃ i j : ℕ, CloseRanks n i j ∧ GoodWord n i j (power n)

def Endpoints (n i j k : ℕ) : Prop :=
  96*(p n:ℝ) ≤ 100*correction i j k ∧
    100*correction i j k ≤ 103*(p n:ℝ)

def Envelope : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ i j, CloseRanks n i j → Endpoints n i j (power n)

end Collision251
#print axioms Collision251.index_pos
#print axioms Collision251.size_interval
