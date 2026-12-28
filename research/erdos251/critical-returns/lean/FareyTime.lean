import NearEquality

/-!
For a nonintegral rational step, the first positive time at the
smallest positive residue determines the lower Farey neighbor.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def FareyTime (a : ℚ) (s : ℕ) : Prop :=
  0 < s ∧ s < a.den ∧ ∃ z : ℤ, (s:ℤ)*a.num-a.den*z=1

variable {a : ℚ} {x : ℝ} {s n : ℕ}

theorem farey_exists (f : 1 < a.den) : ∃ s : ℕ, FareyTime a s := by
  let d : ℤ := a.den
  have y : 0 < d := by unfold d;exact_mod_cast a.den_pos
  have h : Int.gcd a.num d = 1 := by
    rw [Int.gcd_eq_natAbs]
    unfold d
    rw [Int.natAbs_natCast]
    exact a.reduced
  let b := Int.gcdA a.num d
  let c := Int.gcdB a.num d
  have e : (1:ℤ) = a.num*b+d*c := by
    have g := Int.gcd_eq_gcd_ab a.num d
    rw [h,Int.natCast_one] at g
    exact g
  let z := -(a.num*(b/d)+c)
  have k : (b%d)*a.num-d*z=1 := by
    unfold z
    linear_combination -e+a.num*(Int.emod_add_mul_ediv b d)
  have r := Int.emod_nonneg b y.ne'
  have v := Int.emod_lt_of_pos b y
  have p : b%d ≠ 0 := by
    intro t
    rw [t,zero_mul,zero_sub] at k
    have l : (a.den:ℤ) ∣ ((1:ℕ):ℤ) := ⟨-z,by rw [Int.natCast_one,mul_neg];exact k.symm⟩
    exact f.not_ge (Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp l))
  have z1 : ((b%d).toNat:ℤ)<a.den := by rw [Int.toNat_of_nonneg r];exact v
  exact ⟨(b%d).toNat,by omega,by exact_mod_cast z1,z,by rw [Int.toNat_of_nonneg r];exact k⟩

theorem cleared (e : x=a) : (a.den:ℝ)*x=a.num := by
  rw [e,Rat.cast_def]
  field_simp [show (a.den:ℝ) ≠ 0 by exact_mod_cast a.den_nz]

theorem FareyTime.unit_error (h : FareyTime a s) (e : x=a) :
    ∃ z : ℤ, (s:ℝ)*x-z=1/a.den := by
  obtain ⟨z,t⟩ := h.2.2
  refine ⟨z,?_⟩
  rw [eq_div_iff (show (a.den:ℝ) ≠ 0 by exact_mod_cast a.den_nz)]
  have c : (s:ℝ)*a.num-a.den*(z:ℝ)=1 := by exact_mod_cast t
  rw [← cleared e] at c
  linarith only [c]

theorem FareyTime.coordinates (h : FareyTime a s) (e : x=a) (n : ℕ) (z : ℤ) :
    ∃ b l : ℤ, (n:ℤ)=s*b+a.den*l ∧ (a.den:ℝ)*(n*x-z)=b := by
  obtain ⟨v,t⟩ := h.2.2
  refine ⟨(n:ℤ)*a.num-a.den*z,(s:ℤ)*z-n*v,?_,?_⟩
  · linear_combination -(n:ℤ)*t
  push_cast
  rw [← cleared e]
  ring

end Return251
#print axioms Return251.farey_exists
#print axioms Return251.cleared
#print axioms Return251.FareyTime.unit_error
#print axioms Return251.FareyTime.coordinates
