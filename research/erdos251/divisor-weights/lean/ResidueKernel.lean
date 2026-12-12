import SignedTest

/-!
The mutually exclusive choice at a prime is represented by affine
densities on independent choices. Only the unmarked row can have
negative entries. Its variation needs just two count moments.
-/
noncomputable section
namespace Divisor251
open Finset
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

def blank (q u : ℝ) (m : ℕ) := q * (1-(m:ℝ)) / (1-u)

theorem kernel_partition (q b : ℝ) (bit : ι → ℝ) (m : ℕ)
    (hm : ∑ i, bit i = (m:ℝ)) (hb : b ≠ 0)
    (hk : (Fintype.card ι : ℝ)*b < 1) :
    (1-Fintype.card ι*b) * blank q (Fintype.card ι*b) m +
      ∑ i, b * (q * bit i / b) = q := by
  have hn := (sub_pos.mpr hk).ne'
  simp only [blank, ← mul_div_assoc, ← Finset.sum_div, ← Finset.mul_sum, hm]
  field_simp
  ring

theorem blank_mass (q : Ω → ℝ) (m : Ω → ℕ) (u : ℝ)
    (mass : ∑ y, q y = 1) (mean : ∑ y, q y * (m y:ℝ) = u) (hu : u < 1) :
    ∑ y, blank (q y) u (m y) = 1 := by
  simp only [blank, ← Finset.sum_div,mul_sub,mul_one,Finset.sum_sub_distrib,mass,mean]
  exact div_self (sub_pos.mpr hu).ne'

theorem blank_empty (q bit : Ω → ℝ) (m : Ω → ℕ) (u b : ℝ)
    (mass : ∑ y, q y = 1) (mean : ∑ y, q y * (m y:ℝ) = u)
    (hit : ∑ y, q y * bit y = b)
    (mixed : ∑ y, q y * (m y:ℝ) * bit y = b + (u-b)*b)
    (hu : u < 1) :
    ∑ y, blank (q y) u (m y)*(1-bit y) = 1+(u-b)*b/(1-u) := by
  have e (y : Ω) : blank (q y) u (m y)*(1-bit y) =
      (q y - q y*(m y:ℝ) - q y*bit y + q y*(m y:ℝ)*bit y)/(1-u) := by
    unfold blank
    ring
  simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mass, mean, hit, mixed]
  have hn := (sub_pos.mpr hu).ne'
  field_simp
  ring

theorem blank_abs (m : ℕ) : |1-(m:ℝ)| ≤ 1 - (m:ℝ) + m * ((m:ℝ)-1) := by
  cases m with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ k =>
      push_cast
      rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg (α := ℝ) k)])]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem blank_variation (q : Ω → ℝ) (m : Ω → ℕ) (u : ℝ)
    (mass : ∑ y, q y = 1) (mean : ∑ y, q y * (m y:ℝ) = u)
    (second : ∑ y, q y * (m y:ℝ) * ((m y:ℝ)-1) ≤ u^2)
    (hq : ∀ y, 0 ≤ q y) (hu : u < 1) :
    ∑ y, |blank (q y) u (m y)| ≤ 1 + u^2/(1-u) := by
  have h := sub_pos.mpr hu
  have bound (y : Ω) : |blank (q y) u (m y)| ≤
      (q y - q y*(m y:ℝ) + q y*(m y:ℝ)*((m y:ℝ)-1))/(1-u) := by
    rw [blank,abs_div,abs_of_pos h,abs_mul,abs_of_nonneg (hq y)]
    refine div_le_div_of_nonneg_right ?_ h.le
    convert mul_le_mul_of_nonneg_left (blank_abs (m y)) (hq y) using 1
    ring
  apply (Finset.sum_le_sum (fun y _ => bound y)).trans
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,mass,mean,add_div,
    div_self h.ne']
  exact add_le_add le_rfl (div_le_div_of_nonneg_right second h.le)

theorem tensor_mass {P : Type*} [Fintype P] [DecidableEq P]
    (M : P → Ω → ℝ) (hm : ∀ p, ∑ y, M p y = 1) :
    ∑ y : P → Ω, ∏ p, M p (y p) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : P => Ω) M]
  simp [hm]

theorem tensor_variation {P : Type*} [Fintype P] [DecidableEq P]
    (M : P → Ω → ℝ) (v : P → ℝ) (hm : ∀ p, ∑ y, |M p y| ≤ v p) :
    ∑ y : P → Ω, |∏ p, M p (y p)| ≤ ∏ p, v p := by
  simp only [Finset.abs_prod]
  rw [← Fintype.prod_sum (κ := fun _ : P => Ω) (fun p y => |M p y|)]
  apply Finset.prod_le_prod
  · intro p _
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact fun p _ => hm p

end Divisor251

#print axioms Divisor251.kernel_partition
#print axioms Divisor251.blank_mass
#print axioms Divisor251.blank_empty
#print axioms Divisor251.blank_variation
#print axioms Divisor251.tensor_mass
#print axioms Divisor251.tensor_variation
