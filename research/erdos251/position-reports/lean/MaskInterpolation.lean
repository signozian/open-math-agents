import TensorNoise
import MaskLaw
import Mathlib.LinearAlgebra.Lagrange

/-!
The polynomial extrapolation operator is the identity on every
product test involving fewer coordinates than there are sample nodes.
No projection-norm bound on all low-degree functions is needed.
-/
noncomputable section
namespace Report251
open Finset Polynomial
variable {ι J : Type*} {T : ι → Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

def Scheme.fixedSpace (s : Scheme ι J) (T : ι → Type*) [∀ i, Fintype (T i)] :
    Submodule ℝ (Row T → ℝ) where
  carrier := {f | s.apply f = f}
  zero_mem' := by
    funext x
    simp [Scheme.apply,keep,avg]
  add_mem' := by
    intro f g hf hg
    change s.apply f = f at hf
    change s.apply g = g at hg
    change s.apply (f+g) = f+g
    funext x
    have h := congrFun hf x
    have k := congrFun hg x
    simp only [Scheme.apply,keep,avg] at h k
    simp only [Scheme.apply,keep,avg,Pi.add_apply,sum_add_distrib,mul_add,h,k]
  smul_mem' := by
    intro r f hf
    change s.apply f = f at hf
    change s.apply (r • f) = r • f
    funext x
    change s.apply (r • f) x = r * f x
    rw [← congrFun hf x]
    simp only [Scheme.apply,keep,avg,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

variable [DecidableEq J]

def coeff (v : J → ℝ) (i : J) := eval 1 (Lagrange.basis univ v i)

def interpolateMasks (ι : Type*) [Fintype ι] (v : J → ℝ) : Scheme ι (J × Mask ι) where
  A := Prod.snd
  c := fun z => coeff v z.1 * prob (v z.1) z.2

theorem point_recovery (v : J → ℝ) (hv : Function.Injective v)
    (f : (i : ι) → T i → ℝ) (B : Finset ι) (small : B.card < Fintype.card J)
    (inactive : ∀ i, i ∉ B → ∀ z, f i z = 1) :
    (interpolateMasks ι v).apply (tensor f) = tensor f := by
  funext x
  obtain ⟨p,hp,values,last⟩ := degree_test f x B inactive
  have deg : p.degree < (univ : Finset J).card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (hp.trans_lt (by simpa using small : B.card < (univ : Finset J).card))
  have h := congrArg (eval (1:ℝ))
    (Lagrange.eq_interpolate (v := v) (hv.injOn (s := ↑(univ : Finset J))) deg)
  rw [last,Lagrange.interpolate_apply,eval_finsetSum] at h
  rw [h,Scheme.apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [interpolateMasks,eval_mul,eval_C,values,noise,sum_mul,coeff]
  exact sum_congr rfl (fun j _ => by ring)

theorem recovers_one (v : J → ℝ) (hv : Function.Injective v) [Nonempty J] :
    (fun _ : Row T => (1:ℝ)) ∈ (interpolateMasks ι v).fixedSpace T := by
  have h := point_recovery (ι := ι) v hv (fun (i : ι) (_ : T i) => 1)
    ∅ (by simpa using (Fintype.card_pos (α := J))) (by simp)
  change (interpolateMasks ι v).apply (fun _ : Row T => 1) = _
  have e : tensor (fun (i : ι) (_ : T i) => 1) = fun _ => 1 := by
    funext x
    simp [tensor]
  rw [e] at h
  exact h

end Report251
#print axioms Report251.Scheme.fixedSpace
#print axioms Report251.point_recovery
#print axioms Report251.recovers_one
