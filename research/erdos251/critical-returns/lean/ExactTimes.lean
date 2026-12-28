import LastLevel

/-!
An exact return of a rational step occurs at precisely the
multiples of its reduced denominator. Irrational steps have no
positive exact return.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x : ℝ} {a : ℚ} {m M : ℕ}

theorem aligned (e : x=a) : endpoint x 0 m ↔ a.den ∣ m := by
  have y : (a.den:ℝ)*x=a.num := by
    rw [e,Rat.cast_def]
    field_simp [show (a.den:ℝ) ≠ 0 by exact_mod_cast a.den_nz]
  rw [exact_iff]
  constructor
  · rintro ⟨z,t⟩
    have h : (m:ℤ)*a.num=(a.den:ℤ)*z := by
      have u : (m:ℝ)*a.num=(a.den:ℝ)*z := by rw [← y,← t,mul_left_comm]
      exact_mod_cast u
    have k := congrArg Int.natAbs h
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at k
    exact a.reduced.symm.dvd_of_dvd_mul_right ⟨_,k⟩
  rintro ⟨k,rfl⟩
  exact ⟨k*a.num,by push_cast;rw [mul_comm (a.den:ℝ),mul_assoc,y]⟩

theorem rational_count (e : x=a) (M : ℕ) : (edgeSet x 0 M).card=M/a.den := by
  have p := a.den_pos
  have f : edgeSet x 0 M = (Icc 1 (M/a.den)).image (fun k => k*a.den) := by
    ext i
    rw [edgeSet,mem_filter,aligned e,mem_image]
    constructor
    · rintro ⟨v,⟨k,rfl⟩⟩
      obtain ⟨l,u⟩ := mem_Icc.mp v
      have c : 0 < k := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at l;omega
      exact ⟨k,mem_Icc.mpr ⟨c,(Nat.le_div_iff_mul_le p).mpr (by rw [mul_comm];exact u)⟩,mul_comm k a.den⟩
    rintro ⟨k,l,rfl⟩
    obtain ⟨v,u⟩ := mem_Icc.mp l
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos v p,(Nat.le_div_iff_mul_le p).mp u⟩,dvd_mul_left _ _⟩
  rw [f,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right p h),Nat.card_Icc]
  exact Nat.add_sub_cancel _ _

theorem irrational_count (h : Irrational x) (M : ℕ) : (edgeSet x 0 M).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨t,a⟩ := mem_filter.mp hn
  obtain ⟨z,e⟩ := exact_iff.mp a
  exact (h.natCast_mul (Nat.ne_of_gt (mem_Icc.mp t).1)).ne_int z e

end Return251
#print axioms Return251.aligned
#print axioms Return251.rational_count
#print axioms Return251.irrational_count
