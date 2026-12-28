import RationalArc

/-!
Every long enough interval of consecutive multipliers visits
every target arc even after specifying either parity, whenever
a row has no short rational witness.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {n j : ℕ} {r : ℚ}

def Sweep (n : ℕ) : Prop := ∀ (L : ℕ) (v : ℝ) (k : ℤ),
  ∃ m ∈ Ico L (L+2*lengthAt n), 2 ∣ (m:ℤ)-k ∧
  ∃ z : ℤ, |(m:ℝ)*refSum n-z-v| ≤ radius n/8

theorem wide_length (n : ℕ) : 16*2^n ≤ lengthAt n := by
  have l : 2 ≤ sizeAt n := (Nat.prime_nth_prime _).two_le
  rw [mul_comm,lengthAt]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 4)

theorem GridApprox.move (h : GridApprox n r) (a : j < r.den) :
    (2:ℝ)^n*j*|2*refSum n-(r:ℝ)| ≤ 1/16 := by
  have v : (16:ℝ)*2^n*j ≤ lengthAt n*(r.den:ℝ) := by
    exact_mod_cast Nat.mul_le_mul (wide_length n) a.le
  have e := (mul_le_mul_of_nonneg_right v (abs_nonneg _)).trans h.reduced
  linarith only [e]

theorem GridApprox.circle (h : GridApprox n r) (u : 8*2^n < r.den) (v : ℝ) :
    ∃ j : ℕ, j < r.den ∧ ∃ z : ℤ, |(j:ℝ)*(2*refSum n)-z-v| ≤ radius n/8 := by
  obtain ⟨i,p,z,e⟩ := rational_mesh r v
  refine ⟨i,p,z,?_⟩
  have b := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast u.le : (8:ℝ)*2^n ≤ r.den) (abs_nonneg _)).trans e
  have t := abs_add_le ((i:ℝ)*(r:ℝ)-z-v) ((i:ℝ)*(2*refSum n-(r:ℝ)))
  rw [show (i:ℝ)*(r:ℝ)-z-v+i*(2*refSum n-(r:ℝ))=i*(2*refSum n)-z-v by ring,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)] at t
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^n by positivity)
  linarith only [mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2^n),h.move p,b,radial n]

theorem sweeping (h : ¬∃ c : Point, c.tracks n) : Sweep n := by
  intro L v k
  obtain ⟨q,a⟩ := approximation n
  have z : 8*2^n < q.den := lt_of_not_ge (fun y => h (a.tracks y))
  let l := L+((k-L)%2).toNat
  have p : L ≤ l := Nat.le_add_right _ _
  have t : l ≤ L+1 := by unfold l;omega
  have same : 2 ∣ (l:ℤ)-k := by unfold l;omega
  obtain ⟨j,b,w,e⟩ := a.circle z (v-l*refSum n)
  have c := b.trans_le a.1
  refine ⟨l+2*j,mem_Ico.mpr ⟨by omega,by omega⟩,by omega,w,?_⟩
  push_cast
  convert e using 2
  ring

end Projective251
#print axioms Projective251.wide_length
#print axioms Projective251.GridApprox.move
#print axioms Projective251.GridApprox.circle
#print axioms Projective251.sweeping
