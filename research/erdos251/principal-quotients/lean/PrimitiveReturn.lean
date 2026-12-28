import ReturnProfile

/-!
A single reduced fraction suffices when three times the radius
is smaller than its reciprocal denominator. Only integer spacing
is needed to exclude earlier returns.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {p q A : ℕ} {x r : ℝ}

theorem primitive_isolated (k : q.Coprime p) (l : 0 ≤ r) (a : 3*(q:ℝ)*r < 1)
    (s : |(q:ℝ)*x-p| ≤ r) : Isolated x r q := by
  rintro b f t ⟨z,g⟩
  have n : (q:ℤ)*z ≠ (p:ℤ)*b := by
    intro e
    have d : (q:ℤ) ∣ ((p*b:ℕ):ℤ) := ⟨z,by push_cast;exact e.symm⟩
    exact t.not_ge (Nat.le_of_dvd f (k.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp d)))
  have e : (1:ℝ) ≤ |(q:ℝ)*z-(p:ℝ)*b| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr n)
  have w := mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) b)
  have y := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) q)
  have d := mul_le_mul_of_nonneg_right (by exact_mod_cast t.le : (b:ℝ) ≤ q) l
  have h := abs_sub ((b:ℝ)*(q*x-p)) ((q:ℝ)*(b*x-z))
  rw [show (b:ℝ)*(q*x-p)-q*(b*x-z)=(q:ℝ)*z-p*b by ring,abs_mul,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)] at h
  linarith only [e,w,y,d,h,a]

theorem early_copy (s : (A:ℝ)*|(q:ℝ)*x-p| ≤ r)
    (k : ℕ) (h : k ∈ Icc 1 A) : inside (((k*q:ℕ):ℝ)*x) r := by
  refine ⟨(k*p:ℕ),?_⟩
  push_cast
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp h).2 :
    (k:ℝ) ≤ A) (abs_nonneg _)) s

theorem upper_profile (k : q.Coprime p) (g : 0 < q) (l : 0 ≤ r) (u : r ≤ 1/4)
    (a : 3*(q:ℝ)*r < 1) (h : 1 ≤ A)
    (e : (A:ℝ)*(p-q*x) ≤ r) (m : r < ((A:ℝ)+1)*(p-q*x)) :
    Profile x r q A := by
  have f : (0:ℝ) < (p:ℝ)-q*x := pos_of_mul_pos_right (l.trans_lt m) (by positivity)
  have d : (p:ℝ)-q*x ≤ r := (le_mul_of_one_le_left f.le
    (by exact_mod_cast h : (1:ℝ) ≤ A)).trans e
  have w : |(q:ℝ)*x-p|=(p:ℝ)-q*x := by rw [abs_sub_comm,abs_of_pos f]
  have z := w.trans_le d
  apply (primitive_isolated k l a z).profile g l (early_copy (p:=p) (by rw [w];exact e))
  rintro ⟨b,t⟩
  push_cast at t
  have c : (((A:ℤ)+1)*p:ℤ) ≠ b := by
    intro v
    subst b
    push_cast at t
    linarith only [m,(abs_le.mp t).1]
  have v : (1:ℝ) ≤ |((A:ℝ)+1)*p-b| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr c)
  have o := abs_le.mp t
  apply v.not_gt
  rw [abs_lt]
  constructor <;> linarith only [e,d,u,m,l,o.1,o.2]

end Principal251
#print axioms Principal251.primitive_isolated
#print axioms Principal251.early_copy
#print axioms Principal251.upper_profile
