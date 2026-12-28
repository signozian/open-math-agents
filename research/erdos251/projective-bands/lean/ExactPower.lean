import FrameSeed

/-!
The unedited numerator is odd. Every nonzero integer that
clears the finite value must therefore be at least 4^n in
absolute value, including any denominator supplied by a frame.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {n : ℕ} {q a : ℤ} {F : Frame} {c : Point}

theorem dyadic_forced (h : 0 < n) (p : (q:ℝ)*refSum n = a) :
    2^(2*n) ∣ q.natAbs := by
  have f : (bits n:ℝ)*q = 2^(2*n)*(a:ℝ) := by
    rw [← unroll,← p]
    ring
  have e : (bits n:ℤ)*q = 2^(2*n)*a := by exact_mod_cast f
  have v := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at v
  exact ((Nat.coprime_two_left.mpr (bits_odd h)).pow_left _).dvd_of_dvd_mul_left ⟨_,v⟩

theorem dyadic_price (h : 0 < n) (r : q ≠ 0) (p : (q:ℝ)*refSum n = a) :
    (2:ℝ)^(2*n) ≤ |(q:ℝ)| := by
  have v := Nat.le_of_dvd (Int.natAbs_pos.mpr r) (dyadic_forced h p)
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast v

def Frame.coeff (F : Frame) (c : Point) := F.A*c.a + F.B*c.q

theorem Frame.coeff_eval (F : Frame) (c : Point) :
    (F.coeff c:ℝ) = F.lo c.value*c.q := by
  rw [coeff,lo]
  push_cast
  rw [← c.cancel]
  ring

theorem Frame.high_cost (h : 0 < n) (g : F.good ≠ 0) (p : F.on (refSum n) c.value) :
    (2:ℝ)^(2*n) ≤ |F.lo c.value| * c.q := by
  have x := c.pos
  have a : (F.coeff c:ℝ) ≠ 0 := by
    rw [coeff_eval]
    exact mul_ne_zero (regular g p) (by positivity)
  have b : F.coeff c ≠ 0 := by exact_mod_cast a
  have v : (F.coeff c:ℝ)*refSum n = ((F.C*c.a+F.D*c.q:ℤ):ℝ) := by
    rw [coeff_eval,mul_right_comm,mul_comm (F.lo _),p,hi]
    push_cast
    rw [← c.cancel]
    ring
  have u := dyadic_price h b v
  rwa [coeff_eval,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c.q)] at u

end Projective251
#print axioms Projective251.dyadic_forced
#print axioms Projective251.dyadic_price
#print axioms Projective251.Frame.coeff_eval
#print axioms Projective251.Frame.high_cost
