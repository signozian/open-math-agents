import PositiveOrbit
import LocalWidth

/-!
An integer comparison on two finite prime words. The modulus is
a power of two. A positive lower threshold excludes zero itself.
-/
noncomputable section
namespace Collision251
open Remote251

def Within (n : ℕ) (r : ℤ) : Prop :=
  (2:ℤ)^(width n) ≤ 2*n*r ∧ 2*(n:ℤ)*r ≤ 9*2^(width n)

def Trigger (n : ℕ) : Prop :=
  ∃ i j : ℕ, PairAt n i j ∧ ∃ k : ℤ, Within n (raw i j (width n) k)

variable {n i j : ℕ}

theorem PairAt.bounds (h : PairAt n i j) : i ≤ n ∧ j ≤ n := by
  have e := h.high
  omega

theorem window_error (l : 20000 ≤ n) (h : PairAt n i j) (z : ℤ) :
    |(2:ℝ)^(width n)*(4*n*diff classicalTotal i j z) -
      4*n*(raw i j (width n) (link i j z):ℝ)| ≤ 2^(width n) := by
  have r := word_diff i j (width n) z
  convert difference_bound l h.bounds.1 h.bounds.2 using 2
  linear_combination (4*(n:ℝ))*r

theorem detect (l : 20000 ≤ n) (yes : Annulus classicalTotal n) : Trigger n := by
  obtain ⟨i,j,h,z,a,b⟩ := yes
  refine ⟨i,j,h,link i j z,?_⟩
  have t := abs_le.mp (window_error l h z)
  have u := mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^(width n))
  have v := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 2^(width n))
  have p : (2:ℝ)^(width n) ≤ 2*n*(raw i j (width n) (link i j z):ℝ) ∧
      2*n*(raw i j (width n) (link i j z):ℝ) ≤ 9*2^(width n) := by
    constructor <;> linarith only [t.1,t.2,u,v,pow_pos (by norm_num : (0:ℝ)<2) (width n)]
  unfold Within
  exact_mod_cast p

theorem certify (l : 20000 ≤ n) (yes : Trigger n) :
    ∃ i j : ℕ, PairAt n i j ∧ ∃ z : ℤ,
      1 ≤ 4*n*diff classicalTotal i j z ∧ (n:ℝ)*diff classicalTotal i j z ≤ 5 := by
  obtain ⟨i,j,h,k,a,b⟩ := yes
  let z := k+pre i-pre j
  have e : link i j z=k := by unfold link z; ring
  refine ⟨i,j,h,z,?_⟩
  have t := abs_le.mp (window_error l h z)
  rw [e] at t
  have u : (2:ℝ)^(width n) ≤ 2*n*(raw i j (width n) k:ℝ) := by exact_mod_cast a
  have v : 2*n*(raw i j (width n) k:ℝ) ≤ 9*2^(width n) := by exact_mod_cast b
  have p : 0 < (2:ℝ)^(width n) := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith only [t.1,u]
  · apply le_of_mul_le_mul_left _ p
    linarith only [t.2,v,p]

end Collision251
#print axioms Collision251.window_error
#print axioms Collision251.detect
#print axioms Collision251.certify
