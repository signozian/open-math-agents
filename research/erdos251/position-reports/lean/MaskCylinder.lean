import MaskAverage

/-!
Functions of a reported coordinate set and the loss in comparing
two averaged tests across a weight with known conditional bounds.
-/
noncomputable section
namespace Report251
open Finset
variable {ι : Type*} {T : ι → Type*}

def Reads (A : Mask ι) (f : Row T → ℝ) :=
  ∀ x y, (∀ i, A i = true → x i = y i) → f x = f y

def both (A B : Mask ι) : Mask ι := fun i => A i || B i

theorem Reads.mul {A B : Mask ι} {f g : Row T → ℝ} (hf : Reads A f) (hg : Reads B g) :
    Reads (both A B) (fun x => f x * g x) := by
  intro x y eq
  dsimp only
  rw [hf x y (fun i h => eq i (by simp [both,h])),
      hg x y (fun i h => eq i (by simp [both,h]))]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)]

theorem reads_keep (A : Mask ι) (f : Row T → ℝ) : Reads A (keep A f) := by
  intro x y eq
  have ident (z : Row T) : mix A x z = mix A y z := by
    funext i
    by_cases h : A i = true
    · simp [mix,h,eq i h]
    · simp [mix,h]
  simp only [keep,ident]

variable [∀ i, Nonempty (T i)]

theorem Reads.fixed {A : Mask ι} {f : Row T → ℝ} (hf : Reads A f) : keep A f = f := by
  funext x
  have step (y : Row T) : f (mix A x y) = f x := hf _ _ (fun i hi => by simp [mix,hi])
  simp only [keep,step,avg_const]

theorem keep_total (A : Mask ι) (f : Row T → ℝ) : avg (keep A f) = avg f := by
  have con : keep A (fun _ : Row T => (1:ℝ)) = (fun _ => 1) := by
    funext x
    simp [keep,avg_const]
  simpa only [con,one_mul,mul_one] using keep_pair A (fun _ => 1) f

theorem keep_le (A : Mask ι) (f : Row T → ℝ) (x : Row T) :
    |keep A f x| ≤ keep A (fun y => |f y|) x := avg_abs _

theorem keep_one (A : Mask ι) {g : Row T → ℝ} (h : ∀ x, |g x| ≤ 1) (x : Row T) :
    |keep A g x| ≤ 1 := by
  refine (keep_le A g x).trans ?_
  unfold keep
  exact (avg_mono (g := fun _ => 1) (fun _ => h _)).trans_eq (avg_const _)

theorem mix_bound (A B : Mask ι) (w f g : Row T → ℝ) (C : ℝ)
    (pos : 0 ≤ C) (err : ∀ x, |keep (both A B) w x| ≤ C)
    (hg : ∀ x, |g x| ≤ 1) :
    |avg (fun x => w x * (keep A f x * keep B g x))| ≤ C * avg (fun x => |f x|) := by
  have fix := ((reads_keep A f).mul (reads_keep B g)).fixed
  have eq := keep_pair (both A B) w (fun x => keep A f x * keep B g x)
  rw [fix] at eq
  rw [eq]
  apply (avg_abs _).trans
  calc
    _ ≤ avg (fun x => C * keep A (fun y => |f y|) x) := by
      apply avg_mono
      intro x
      rw [abs_mul,abs_mul]
      exact mul_le_mul (err x)
        ((mul_le_of_le_one_right (abs_nonneg _) (keep_one B hg x)).trans (keep_le A f x))
        (by positivity) pos
    _ = _ := by
      rw [show avg (fun x => C * keep A (fun y => |f y|) x) =
        C * avg (keep A (fun y => |f y|)) by rw [avg,avg,← mul_sum,mul_left_comm]]
      rw [keep_total]

end Report251
#print axioms Report251.Reads.fixed
#print axioms Report251.keep_total
#print axioms Report251.mix_bound
