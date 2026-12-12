import Forecast

/-!
A single mixed test. Its coefficient is the sum of the contributions
from the current cell and both later branches with fixed discount.
This formulation does not require a separate inequality at every node.
-/

noncomputable section
namespace Cell251
open Finset Remote251
variable {Ω : Type} [Fintype Ω] {b : Box}

def normalizer : ℕ → ℝ
  | 0 => 0
  | n+1 => 1+(402/coeff)*normalizer n

theorem norm_lower (n : ℕ) (hn : n ≤ 200000) : (2/5:ℝ)*n ≤ normalizer n := by
  induction n with
  | zero => norm_num [normalizer]
  | succ n ih =>
    rw [normalizer,Nat.cast_succ]
    have h := ih (by omega)
    have small : (n:ℝ) ≤ 200000 := by exact_mod_cast (show n ≤ 200000 by omega)
    unfold coeff
    linarith only [small,h]

def joinValue (μ : Ω → ℝ) (P : Ω → ℕ → ℕ → ℝ)
    (w : Ω → ℕ → ℝ) (q : Plan b) (z A : ℕ) (d e : ℕ → ℕ → ℝ) :=
  avg A (fun j => avg q.S (fun s =>
    mass (child μ w (z+j+s)) (fun x => P x q.D (z+j+s)) +
      (d j s+401*e j s)/coeff))

/-- The value at the last argument is computed by a finite tree.
The moment input does not refer to P or to any prime tail. -/
inductive Mixture (P : Ω → ℕ → ℕ → ℝ) :
    ℕ → (Ω → ℝ) → Box → ℕ → ℕ → ℝ → Prop where
  | stop (μ : Ω → ℝ) (b : Box) (z A : ℕ) (pos : ∀ x, 0 ≤ μ x) :
      Mixture P 0 μ b z A 0
  | step {n : ℕ} {μ : Ω → ℝ} {b : Box} {z A : ℕ} (q : Plan b) (w : Ω → ℕ → ℝ)
      (room : b.H ≤ A) (mom : Moments μ w q z A) (d e : ℕ → ℕ → ℝ)
      (near : ∀ j < A, ∀ s < q.S, Mixture P n
        (child μ w (z+j+s)) q.next (z+j+s+q.D) q.D (d j s))
      (far : ∀ j < A, ∀ s < q.S, Mixture P n
        (child μ w (z+j+s)) q.next (z+j+s+q.E) q.E (e j s)) :
      Mixture P (n+1) μ b z A (joinValue μ P w q z A d e)

theorem mean_shifted {f g : ℕ → ℝ} {a : ℝ} {R : ℕ} (hr : 0 < R)
    (h : ∀ i < R, f i ≤ g i+a) : avg R f ≤ avg R g + a := by
  have b := avg_mono R (g:=fun i => g i+a) h
  rwa [avg_plus,avg_constant hr] at b

theorem join_bound {P : Ω → ℕ → ℕ → ℝ} {μ : Ω → ℝ} (v : Ω → Data)
    (link : ∀ x D t, P x D t ≤ flag (high (v x) t 1 (10*D)))
    (q : Plan b) (w : Ω → ℕ → ℝ) {z A : ℕ} (room : b.H ≤ A)
    (mom : Moments μ w q z A) {d e : ℕ → ℕ → ℝ} {K : ℝ}
    (ld : ∀ j < A, ∀ s < q.S, d j s ≤ coeff *
      expected (child μ w (z+j+s)) v q.next (z+j+s+q.D) q.D + K)
    (le : ∀ j < A, ∀ s < q.S, e j s ≤ coeff *
      expected (child μ w (z+j+s)) v q.next (z+j+s+q.E) q.E + K) :
    joinValue μ P w q z A d e ≤ weighted μ v w q A z + 402/coeff*K := by
  have ap : 0 < A := by exact_mod_cast b.positive.trans_le room
  unfold joinValue weighted measured
  rw [mass_average]
  apply mean_shifted ap
  intro j hj
  rw [mass_average]
  apply mean_shifted q.shift
  intro s hs
  rw [child_identity]
  have pos (x : Ω) : 0 ≤ child μ w (z+j+s) x :=
    mul_nonneg (mom.positive x) (mom.positive_w x _ (by omega))
  have p := mass_mono pos (fun x => link x q.D (z+j+s))
  have a := ld j hj s hs
  have c := le j hj s hs
  unfold signal coeff
  unfold coeff at a c
  field_simp
  linarith only [p,a,c]

theorem total_bound {P : Ω → ℕ → ℕ → ℝ}
    (v : Ω → Data) (link : ∀ x D t, P x D t ≤ flag (high (v x) t 1 (10*D)))
    {n : ℕ} {μ : Ω → ℝ} {z A : ℕ} {F : ℝ} (mix : Mixture P n μ b z A F) :
    F ≤ coeff * expected μ v b z A + normalizer n/10000 := by
  induction mix with
  | stop μ b z A pos =>
    have h : 0 ≤ expected μ v b z A :=
      sum_nonneg fun x _ => mul_nonneg (pos x) (div_nonneg (sum_nonneg fun j _ =>
       (cost_bounds (v x) (z+j) b.L b.H).1) (by positivity))
    rw [normalizer]
    unfold coeff
    linarith only [h]
  | @step n μ b z A q w room mom d e _ _ left right =>
    have h := join_bound v link q w room mom left right
    have a := integrated μ v w q z A room mom
    rw [normalizer]
    linarith only [h,a]

theorem limit_violation {P : Ω → ℕ → ℕ → ℝ}
    (v : Ω → Data) (link : ∀ x D t, P x D t ≤ flag (high (v x) t 1 (10*D)))
    {n : ℕ} {μ : Ω → ℝ} {z A : ℕ} {F : ℝ} (mix : Mixture P n μ b z A F)
    (start : expected μ v b z A ≤ 3/2) (depth : n=200000) :
    F < normalizer n/100 := by
  have a := total_bound v link mix
  have low := norm_lower n depth.le
  have b1 : (n:ℝ) = 200000 := by exact_mod_cast depth
  unfold coeff at a
  linarith only [a,low,b1,start]

#print axioms Cell251.norm_lower
#print axioms Cell251.join_bound
#print axioms Cell251.total_bound
#print axioms Cell251.limit_violation
end Cell251
