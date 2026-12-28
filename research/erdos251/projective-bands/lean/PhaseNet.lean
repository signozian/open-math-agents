import CoveringPair

/-!
A finite two-column condition places a hit near every point of
the real circle for each multiplier parity, on every translated
interval of the stated length.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def halfSpan (n : ℕ) := 2^n*(sizeAt n)^3

def narrow (n : ℕ) (c : Column) : Prop :=
  4*|(c.q:ℝ)| ≤ halfSpan n ∧
    4*height n*|c.gap (refSum n)| ≤ radius n

def Net (n : ℕ) : Prop := ∃ c d : Column, independent c d ∧ narrow n c ∧ narrow n d

variable {n : ℕ}

theorem half_pos (n : ℕ) : 0 < halfSpan n :=
  Nat.mul_pos (by positivity) (pow_pos (size_pos _) _)

theorem height_four (n : ℕ) : 4 ≤ height n := by
  have v : 2*n+6+2 ≤ sizeAt n := Nat.add_two_le_nth_prime (2*n+6)
  unfold height
  exact_mod_cast (show 4 ≤ sizeAt n by omega)

theorem narrow.price {c : Column} (a : narrow n c) :
    16*|c.gap (refSum n)| ≤ radius n := by
  have b := mul_le_mul_of_nonneg_right (height_four n) (abs_nonneg (c.gap (refSum n)))
  linarith only [b,a.2]

theorem Net.translate (g : Net n) (L : ℕ) (v : ℝ) (k : ℤ) :
    ∃ m ∈ Ico L (L+2*halfSpan n), 2 ∣ (m:ℤ)-k ∧
    ∃ z : ℤ, |(m:ℝ)*refSum n-z-v| ≤ radius n/8 := by
  obtain ⟨c,d,p,a,b⟩ := g
  obtain ⟨m,z,u,s,t⟩ := parity_cover p (refSum n) ((L:ℝ)+halfSpan n) v k
  have pos : (0:ℝ) < halfSpan n := by exact_mod_cast half_pos n
  have lo : (L:ℝ) ≤ m := by
    linarith only [(abs_le.mp s).1,a.1,b.1,pos]
  have hi : (m:ℝ) < L+2*halfSpan n := by
    linarith only [(abs_le.mp s).2,a.1,b.1,pos]
  have y : (L:ℤ) ≤ m := by exact_mod_cast lo
  have w : m < (L:ℤ)+2*halfSpan n := by exact_mod_cast hi
  have h : 0 ≤ m := by omega
  refine ⟨m.toNat,mem_Ico.mpr ⟨by omega,by omega⟩,by rwa [Int.toNat_of_nonneg h],z,?_⟩
  have r : (m.toNat:ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg h
  rw [r]
  linarith only [t,narrow.price a,narrow.price b]

theorem Net.observed (g : Net n) : observed n := by
  obtain ⟨m,p,_,z,u⟩ := g.translate (lengthAt n) 0 1
  have v : 2*halfSpan n ≤ lengthAt n := by
    rw [mul_comm 2,show lengthAt n=halfSpan n*sizeAt n by unfold lengthAt halfSpan;ring]
    exact Nat.mul_le_mul_left _ (show 2 ≤ sizeAt n from (Nat.prime_nth_prime _).two_le)
  obtain ⟨a,b⟩ := mem_Ico.mp p
  rw [sub_zero] at u
  exact ⟨m,mem_Ico.mpr ⟨a,by omega⟩,z,u⟩

end Projective251
#print axioms Projective251.half_pos
#print axioms Projective251.height_four
#print axioms Projective251.narrow.price
#print axioms Projective251.Net.translate
#print axioms Projective251.Net.observed
