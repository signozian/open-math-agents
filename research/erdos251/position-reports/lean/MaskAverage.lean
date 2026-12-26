import ExactMarginal

/-!
A uniform product with arbitrary finite nonempty coordinate alphabets.
Swapping unretained letters between two independent rows proves
self-adjointness of the coordinate averaging operator.
-/
noncomputable section
namespace Report251
open Finset

def share (Ω : Type*) [Fintype Ω] : ℝ := (Fintype.card Ω : ℝ)⁻¹

def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) := share Ω * ∑ x, f x

theorem share_pos (Ω : Type*) [Fintype Ω] [Nonempty Ω] : 0 < share Ω := by
  unfold share
  positivity

theorem mass {Ω : Type*} [Fintype Ω] [Nonempty Ω] : (∑ _ : Ω, share Ω) = 1 := by
  have ne : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [share,ne]

theorem avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (a : ℝ) :
    avg (fun _ : Ω => a) = a := by
  unfold avg
  rw [mul_sum,← sum_mul,mass,one_mul]

theorem avg_mono {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f g : Ω → ℝ}
    (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) (share_pos _).le

theorem avg_abs {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    |avg f| ≤ avg (fun x => |f x|) := by
  rw [avg,avg,abs_mul,abs_of_pos (share_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (share_pos _).le

variable {ι : Type*} {T : ι → Type*}
abbrev Row {ι : Type*} (T : ι → Type*) := (i : ι) → T i
abbrev Mask (ι : Type*) := ι → Bool

def mix (A : Mask ι) (x y : Row T) : Row T :=
  fun i => if A i then x i else y i

def swapOutside (T : ι → Type*) (A : Mask ι) : Row T × Row T ≃ Row T × Row T where
  toFun z := (mix A z.1 z.2, mix A z.2 z.1)
  invFun z := (mix A z.1 z.2, mix A z.2 z.1)
  left_inv z := by
    apply Prod.ext <;> funext i <;> cases h : A i <;> simp [mix,h]
  right_inv z := by
    apply Prod.ext <;> funext i <;> cases h : A i <;> simp [mix,h]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)]

def keep (A : Mask ι) (f : Row T → ℝ) (x : Row T) :=
  avg (fun y => f (mix A x y))

theorem keep_pair (A : Mask ι) (f g : Row T → ℝ) :
    avg (fun x => f x * keep A g x) = avg (fun x => keep A f x * g x) := by
  have h := Fintype.sum_equiv (swapOutside T A)
    (fun z => f z.1 * g (mix A z.1 z.2))
    (fun z => f (mix A z.1 z.2) * g z.1) (by
      intro z
      have back : mix A (mix A z.1 z.2) (mix A z.2 z.1) = z.1 := by
        funext i
        cases e : A i <;> simp [mix,e]
      change _ = f (mix A (mix A z.1 z.2) (mix A z.2 z.1)) * g (mix A z.1 z.2)
      rw [back])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [avg,keep]
  have pull (u v : ℝ) : u*(share (Row T)*v) = share (Row T)*(u*v) := mul_left_comm _ _ _
  simp only [pull,mul_assoc]
  simp only [← sum_mul,← mul_sum] at h
  simp only [← mul_sum,h]

end Report251
#print axioms Report251.mass
#print axioms Report251.swapOutside
#print axioms Report251.keep_pair
