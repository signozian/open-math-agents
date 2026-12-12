import LogLevel

/-!
One prescribed sequence of bands. An upper bound saving any fixed
positive power of the logarithm on arbitrarily late bands implies
irrationality. No lower-density input is required for this width.
-/

noncomputable section
namespace Spectrum251
open Filter

def root (j : ℕ) := j.log2.sqrt
def lengthScale (j : ℕ) := j/(8*root j)
def extension (j : ℕ) := 960*root j
def value (j : ℕ) := statistic j (lengthScale j) (extension j)
def maxModulus (j : ℕ) := ((2:ℕ)^(8*lengthScale j))^2

theorem root_big (j b : ℕ) (size : 2^(b^2) ≤ j) :
    b ≤ root j := by
  have jp : 0 < j := lt_of_lt_of_le (by positivity) size
  exact Nat.le_sqrt'.mpr ((Nat.le_log2 jp.ne').mpr size)

theorem root_bound (j : ℕ) : root j*root j ≤ j.log2 := Nat.sqrt_le _

theorem subpower (j r : ℕ) (h : 2*r ≤ root j) :
    maxModulus j ^ r ≤ 2^j := by
  rw [maxModulus,← pow_mul,← pow_mul]
  apply pow_le_pow_right₀ (by decide)
  calc
    8*lengthScale j*(2*r) ≤ 8*lengthScale j*root j :=
      Nat.mul_le_mul_left _ h
    _ = 8*root j*(j/(8*root j)) := by unfold lengthScale;ring
    _ ≤ j := Nat.mul_div_le _ _

theorem short_history (j r : ℕ) (h : 1925*r ≤ root j) (p : 0 < root j) :
    r*(precision j (extension j) - Response251.width j) ≤ j.log2 := by
  unfold precision extension
  rw [Nat.add_sub_cancel_left]
  calc
    _ ≤ r*(1925*root j) := Nat.mul_le_mul_left _ (by omega)
    _ = 1925*r*root j := by ring
    _ ≤ root j*root j := Nat.mul_le_mul_right _ h
    _ ≤ j.log2 := root_bound _

theorem legal (j : ℕ) (h : 16 ≤ root j) :
    allowed j (lengthScale j) (extension j) := by
  have n : root j*root j ≤ j := (root_bound j).trans (Nat.log2_le_self _)
  have size := (Nat.mul_le_mul_right _ h).trans n
  have bp : 0 < 8*root j := by omega
  have fit : 8*root j ≤ j := by omega
  have early := trunc j (8*root j) bp fit
  unfold allowed lengthScale extension
  refine ⟨Nat.div_pos fit bp,?_,?_,by omega⟩
  · have hi : 8 ≤ 8*root j := by omega
    exact (Nat.mul_le_mul_right _ hi).trans (Nat.mul_div_le j _)
  · apply (Nat.mul_le_mul_left 60 early).trans
    exact le_of_eq (by ring)

theorem threshold_lower (j r : ℕ) (rp : 0 < r) (big : 1921*r ≤ root j) :
    1/(2:ℝ)^(j.log2/r) ≤ threshold (extension j) := by
  have h : 0 < root j := by omega
  have bound : 2*extension j+1 ≤ j.log2/r := by
    apply (Nat.le_div_iff_mul_le rp).mpr
    calc
      _ ≤ 1921*root j*r := Nat.mul_le_mul_right _ (by unfold extension;omega)
      _ = 1921*r*root j := by ring
      _ ≤ root j*root j := Nat.mul_le_mul_right _ big
      _ ≤ j.log2 := root_bound _
  have small := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) bound)
  rw [pow_succ,pow_mul,show (2:ℝ)^2=4 by norm_num,mul_comm ((4:ℝ)^(extension j))] at small
  exact small

def Cancellation : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ B : ℕ, ∃ j ≥ B, value j ≤ 1/(2:ℝ)^(j.log2/r)

theorem eventual (fail : ¬ (type_of% @Erdos251.erdos_251)) (r : ℕ) (rp : 0 < r) :
    ∀ᶠ j : ℕ in atTop, 1/(2:ℝ)^(j.log2/r) < value j := by
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (2^((1921*r)^2)),
    Advantage251.scheduled_integral fail] with j hj large int
  have h := root_big j (1921*r) large
  exact (threshold_lower j r rp h).trans_lt (rational_lower j _ _ hj (legal j (by omega)) int)

theorem subpower_pinned (gain : Cancellation) : type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨r,rp,obs⟩ := gain
  obtain ⟨N,h⟩ := eventually_atTop.1 (eventual fail r rp)
  obtain ⟨j,hj,low⟩ := obs N
  exact (not_lt_of_ge low) (h j hj)

#print axioms Spectrum251.subpower
#print axioms Spectrum251.short_history
#print axioms Spectrum251.eventual
#print axioms Spectrum251.subpower_pinned
end Spectrum251
