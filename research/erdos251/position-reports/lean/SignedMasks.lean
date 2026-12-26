import MaskCylinder

/-!
A signed combination of ordinary coordinate averages. The estimates
use a bound for each pair of masks before summing their costs.
-/
noncomputable section
namespace Report251
open Finset

structure Scheme (ι J : Type*) where
  A : J → Mask ι
  c : J → ℝ

namespace Scheme
variable {ι J : Type*} {T : ι → Type*} [Fintype J] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (T i)]

def apply (s : Scheme ι J) (f : Row T → ℝ) (x : Row T) :=
  ∑ j, s.c j * keep (s.A j) f x

def weight (s : Scheme ι J) := ∑ j, |s.c j|

def loss (s : Scheme ι J) (D : Mask ι → ℝ) :=
  ∑ i, ∑ j, |s.c i| * |s.c j| * D (both (s.A i) (s.A j))

theorem adjoint (s : Scheme ι J) (f g : Row T → ℝ) :
    avg (fun x => f x * s.apply g x) = avg (fun x => s.apply f x * g x) := by
  have pull (c : J → ℝ) (a : ℝ) (j : J) (z : ℝ) :
      a * (c j * z) = c j * (a*z) := mul_left_comm _ _ _
  simp only [avg,apply,mul_sum,sum_mul,pull s.c,mul_assoc]
  rw [sum_comm,sum_comm (s := (univ : Finset (Row T))) (t := (univ : Finset J))]
  apply sum_congr rfl
  intro j _
  simpa only [avg,mul_sum,pull s.c,← mul_sum] using
    congrArg (fun a => s.c j * a) (keep_pair (s.A j) f g)

variable [∀ i, Nonempty (T i)]

theorem bounded (s : Scheme ι J) (f : Row T → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : Row T) :
    |s.apply f x| ≤ s.weight := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (keep_one _ hf _)

theorem corrected (s : Scheme ι J) (w f g : Row T → ℝ) (D : Mask ι → ℝ)
    (pos : ∀ A, 0 ≤ D A) (mixing : ∀ A x, |keep A w x| ≤ D A)
    (hg : ∀ x, |g x| ≤ 1) :
    |avg (fun x => w x * (s.apply f x * s.apply g x))| ≤
      s.loss D * avg (fun x => |f x|) := by
  let a (i j : J) (x : Row T) := w x * (keep (s.A i) f x * keep (s.A j) g x)
  have e (x : Row T) : w x * (s.apply f x * s.apply g x) =
      ∑ i, ∑ j, (s.c i*s.c j) * a i j x := by
    unfold apply
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    exact sum_congr rfl (fun _ _ => by unfold a; ring)
  have e' : avg (fun x => w x * (s.apply f x * s.apply g x)) =
      ∑ i, ∑ j, (s.c i*s.c j) * avg (a i j) := by
    simp_rw [e]
    unfold avg
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum,mul_left_comm]
  rw [e',loss,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul,abs_mul,mul_assoc (|s.c i| * |s.c j|)]
  exact mul_le_mul_of_nonneg_left
    (mix_bound _ _ w f g _ (pos _) (mixing _) hg) (by positivity)

end Scheme
end Report251
#print axioms Report251.Scheme.adjoint
#print axioms Report251.Scheme.bounded
#print axioms Report251.Scheme.corrected
