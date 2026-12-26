import MaskCylinder

/-!
On a finite product the modulus of a masked character mean is exactly
the product of the moduli at the coordinates that were resampled.
-/
noncomputable section
namespace Report251
open Finset

def expectC {Ω : Type*} [Fintype Ω] (f : Ω → ℂ) : ℂ := (share Ω : ℂ) * ∑ x, f x

theorem expectC_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (z : ℂ) :
    expectC (fun _ : Ω => z) = z := by
  have h : (Fintype.card Ω:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Ω)).ne'
  simp [expectC,share,h]

theorem norm_expectC {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f : Ω → ℂ}
    (unit : ∀ x, ‖f x‖ = 1) : ‖expectC f‖ ≤ 1 := by
  have h := norm_sum_le univ f
  rw [expectC,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (share_pos _)]
  refine (mul_le_mul_of_nonneg_left h (share_pos _).le).trans_eq ?_
  simpa only [unit,avg] using (avg_const (Ω := Ω) 1)

variable {ι : Type*} {T : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)]

def overlap (d : ι → ℝ) (A : Mask ι) :=
  ∏ i, if A i then (1:ℝ) else d i

theorem factorC (ξ : (i : ι) → T i → ℂ) :
    expectC (fun x : Row T => ∏ i, ξ i (x i)) = ∏ i, expectC (ξ i) := by
  simp only [expectC,prod_mul_distrib,Fintype.prod_sum]
  congr 1
  simp only [share,Row,Fintype.card_pi,Nat.cast_prod,Complex.ofReal_inv,
    Complex.ofReal_prod,prod_inv_distrib,Complex.ofReal_natCast]

variable [∀ i, Nonempty (T i)]

theorem overlap_eq (ξ : (i : ι) → T i → ℂ) (unit : ∀ i x, ‖ξ i x‖ = 1)
    (A : Mask ι) (x : Row T) :
    ‖expectC (fun y : Row T => ∏ i, ξ i (mix A x y i))‖ =
      overlap (fun i => ‖expectC (ξ i)‖) A := by
  let g (i : ι) (z : T i) := ξ i (if A i then x i else z)
  change ‖expectC (fun y : Row T => ∏ i, g i (y i))‖ = _
  rw [factorC,norm_prod,overlap]
  apply prod_congr rfl
  intro i _
  cases e : A i <;> simp [g,e,expectC_const,unit]

theorem single_mode (ξ : (i : ι) → T i → ℂ) (unit : ∀ i x, ‖ξ i x‖ = 1)
    (a : ℂ) (A : Mask ι) (x : Row T) :
    |keep A (fun z : Row T => (a * ∏ i, ξ i (z i)).re) x| ≤
      ‖a‖ * overlap (fun i => ‖expectC (ξ i)‖) A := by
  rw [← overlap_eq ξ unit A x,← norm_mul]
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [keep,avg,expectC,mul_left_comm a,Complex.re_ofReal_mul,
    mul_sum univ _ a,Complex.re_sum]

end Report251
#print axioms Report251.norm_expectC
#print axioms Report251.factorC
#print axioms Report251.overlap_eq
#print axioms Report251.single_mode
