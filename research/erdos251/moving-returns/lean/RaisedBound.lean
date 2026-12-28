import PathCheck
import OrbitBox
import AdjacentBarrier

/-!
Each certified pair forces a larger permitted height at the same
position, unless that position already gives a value above one half.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Principal251

def High (n h : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ h → ∀ a : ℤ, 1 < 2*(h:ℝ) * |(q:ℝ)*phase n-a|

variable {n h b d l : ℕ}

theorem lower_barrier (f : lowerOK n h b d) (u : h ≤ l) (v : l < b+d) :
    High n l := by
  let a := b*literal/modulus n
  let c := d*literal/modulus n+1
  obtain ⟨j,w,e,g,_,z,p,s⟩ := f
  have m := orbit_box j
  change Box (phase n) literal (2^38) (modulus n) at m
  obtain ⟨k,r,t⟩ := m
  have x : (0:ℝ) < modulus n := by exact_mod_cast k
  have y : (0:ℝ) < h := by exact_mod_cast w
  have b1 : (1:ℝ)/(2*h) < b*phase n-a := by
    have i : 2*(h:ℝ)*(a*(modulus n:ℝ))+modulus n < 2*h*(b*(literal:ℝ)) := by
      exact_mod_cast p
    have o := mul_le_mul_of_nonneg_left r
      (by positivity : (0:ℝ) ≤ 2*(h:ℝ)*b)
    rw [div_lt_iff₀ (by positivity)]
    apply (mul_lt_mul_iff_right₀ x).mp
    linarith only [i,o]
  have d1 : (1:ℝ)/(2*h) < c-d*phase n := by
    have i : 2*(h:ℝ)*(d*((literal:ℝ)+((2^38:ℕ):ℝ)))+modulus n <
        2*h*(c*(modulus n:ℝ)) := by exact_mod_cast s
    have o := mul_le_mul_of_nonneg_left t
      (by positivity : (0:ℝ) ≤ 2*(h:ℝ)*d)
    rw [div_lt_iff₀ (by positivity)]
    apply (mul_lt_mul_iff_right₀ x).mp
    linarith only [i,o]
  intro q t p m
  have k1 := barrier (a:=a) (c:=c) z e g t (p.trans_lt v) m
    (by positivity : (0:ℝ) ≤ 1/(2*h)) b1 d1
  rw [div_lt_iff₀ (by positivity),mul_comm] at k1
  apply k1.trans_le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast u) (by norm_num)) (abs_nonneg _)

end Parity251
#print axioms Parity251.lower_barrier
