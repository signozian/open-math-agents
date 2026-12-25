import ForwardPhase

/-!
Folding a finite history at a dyadic frequency. Under rationality the
fold is the phase of the actual height. At step h inside a gap the
formula uses only earlier positions and h itself.
-/
noncomputable section
namespace Phase251
open Finset Remote251

def Grid (d : ℕ) := ∀ n : ℕ, ∃ z : ℤ, d * G n = (z:ℝ)
def rate (d k : ℕ) : ℝ := d/(2:ℝ)^k
def truePhase (a : ℝ) (n : ℕ) : ℂ := rot (a * G n)
def amp (u a : ℝ) : ℂ := (u:ℂ) * (rot a - 1)

def folded (d k : ℕ) : Rule :=
  fun n h => rot (-(rate d k)*(2 * (word (n-(k-1)) (k-1):ℝ) + h))

theorem grid_of_integral (d : ℕ) (z : ℤ) (int : (d:ℝ)*classicalTotal = z) : Grid d := by
  intro n
  refine ⟨(2:ℤ)^n * z - (d:ℤ)*(pre n + (p n:ℤ)),?_⟩
  unfold G T
  rw [← classicalTotal_eq]
  push_cast
  rw [← int]
  ring

@[simp] theorem norm_true (a : ℝ) (n : ℕ) : ‖truePhase a n‖ = 1 := rot_unit _

theorem folded_val (d k n h : ℕ) (ok : Grid d) (hk : 1 ≤ k) (kn : k ≤ n) :
    folded d k n h = truePhase (2*rate d k) n * rot (-rate d k * h) := by
  obtain ⟨z,hz⟩ := ok (n-(k-1))
  have e := block_identity (n-(k-1)) (k-1)
  rw [Nat.sub_add_cancel (by omega)] at e
  have identity :
      2*rate d k * G n + -rate d k*h =
        (z:ℝ) + -rate d k * (2*(word (n-(k-1)) (k-1):ℝ)+h) := by
    unfold rate
    rw [← hz,show (2:ℝ)^k = 2^(k-1)*2 by
      rw [← pow_succ,Nat.sub_add_cancel hk]]
    field_simp
    linear_combination -2 * (d:ℝ) * e
  rw [folded,truePhase,← rot_add,identity,rot_add,rot_int,one_mul]

theorem folded_endpoint (d k n : ℕ) (ok : Grid d) (hk : 1 ≤ k) (kn : k ≤ n) :
    folded d k n (g n) = truePhase (rate d k) (n+1) := by
  rw [folded_val d k n _ ok hk kn,truePhase,truePhase,← rot_add,G_succ]
  congr 1
  ring

theorem backward_identity (d k n : ℕ) (u : ℝ) (hu : 1 ≤ u)
    (ok : Grid d) (hk : 1 ≤ k) (kn : k ≤ n) :
    amp u (rate d k) * contrast u n (folded d k) =
      (1+amp u (rate d k)) * truePhase (rate d k) (n+1) - truePhase (2*rate d k) n := by
  let a := rate d k
  have scale (v : ℂ) : amp u a * (v/(u:ℂ)) = -(1-rot a) * v := by
    have nz : (u:ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by linarith)
    unfold amp
    field_simp
    ring
  have sumStep : (1-rot a) * (∑ i ∈ range (g n), folded d k n (i+1)) =
      truePhase a (n+1) - truePhase (2*a) n := by
    have h := backwards_sum (truePhase (2*a) n) (-a) (g n)
    rw [neg_neg] at h
    rw [← folded_endpoint d k n ok hk kn]
    simpa only [folded_val d k n _ ok hk kn,Nat.cast_add,Nat.cast_one,a] using h
  rw [contrast,mul_sub,folded_endpoint d k n ok hk kn,scale,neg_mul,sumStep]
  unfold a
  ring

end Phase251
#print axioms Phase251.grid_of_integral
#print axioms Phase251.backward_identity
