import FareyUpper

/-!
All positive multiples of the first maximizing time that are in
the first period attain the same optimal frequency. Conversely,
these are all the maximizing lengths.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {s q n : ℕ} {a : ℚ}

theorem copy_slope (g : Critical x r p q) (e : x=a)
    (f : FareyTime a s) (w : 1/(a.den:ℝ) < r)
    (k : ℕ) (b : 0 < k) (t : k*s < a.den) :
    (openCount x r (k*s):ℝ) = ((k*s:ℕ):ℝ)*slope a s q r := by
  obtain ⟨z,v⟩ := f.unit_error e
  have o : ((k*s:ℕ):ℝ)*x-((k*z:ℤ):ℝ) = (k:ℝ)/a.den := by
    push_cast
    rw [mul_assoc,← mul_sub,v,mul_one_div]
  have u : (0:ℝ)<a.den := by exact_mod_cast a.den_pos
  have d := (f.far e g w).1
  have h : (k:ℝ)/a.den < r := by
    rw [div_lt_iff₀ u]
    have l := mul_lt_mul_of_pos_right d (Nat.cast_pos.mpr b : (0:ℝ)<k)
    have j := mul_lt_mul_of_pos_right (by exact_mod_cast t : (k:ℝ)*s<a.den) g.active
    linarith only [l,j]
  have l : 0 ≤ ((k*s:ℕ):ℝ)*x-((k*z:ℤ):ℝ) := o.symm ▸ (div_nonneg (Nat.cast_nonneg k) u.le)
  have j : strictHit x r (k*s) := ⟨k*z,by rw [abs_of_nonneg l];exact o.trans_lt h⟩
  have y := Nat.div_eq_of_lt (g.early e t j)
  have t₁ : ((k*s:ℕ):ℤ) = (s:ℤ)*(k:ℤ)+a.den*(0:ℤ) := by push_cast;ring
  have t₂ : (a.den:ℝ)*(((k*s:ℕ):ℝ)*x-((k*z:ℤ):ℝ))=k := by
    rw [o,mul_div_cancel₀ _ u.ne']
  have g₀ := slope_identity g e f t₁ t₂ (Nat.mul_pos b f.1) l (o.trans_lt h)
  rw [y,Nat.cast_zero,Int.cast_zero,mul_zero,mul_zero,sub_zero] at g₀
  exact (sub_eq_zero.mp ((mul_eq_zero.mp g₀).resolve_left
    (by exact_mod_cast f.1.ne' : (s:ℝ) ≠ 0))).symm

theorem FareyTime.maximizers (f : FareyTime a s) (e : x=a)
    (g : Critical x r p q) (w : 1/(a.den:ℝ) < r) (k : 0 < n) :
    (openCount x r n:ℝ)/n=slope a s q r ↔ s ∣ n ∧ n<a.den := by
  rw [div_eq_iff (by exact_mod_cast k.ne' : (n:ℝ) ≠ 0),mul_comm (slope a s q r)]
  refine ⟨(farey_upper g e f w n).2 k,?_⟩
  rintro ⟨⟨b,d⟩,h⟩
  rw [mul_comm] at d
  subst n
  exact copy_slope g e f w b (Nat.pos_of_mul_pos_right k) h

theorem FareyTime.maximum (f : FareyTime a s) (e : x=a)
    (g : Critical x r p q) (w : 1/(a.den:ℝ) < r) :
    IsGreatest (rates x r) (slope a s q r) := by
  refine ⟨⟨s,f.1,(f.maximizers e g w f.1).mpr ⟨dvd_refl _,f.2.1⟩⟩,?_⟩
  rintro _ ⟨M,l,rfl⟩
  rw [div_le_iff₀ (by exact_mod_cast l : (0:ℝ)<M),mul_comm (slope a s q r)]
  exact (farey_upper g e f w M).1

end Return251
#print axioms Return251.copy_slope
#print axioms Return251.FareyTime.maximizers
#print axioms Return251.FareyTime.maximum
