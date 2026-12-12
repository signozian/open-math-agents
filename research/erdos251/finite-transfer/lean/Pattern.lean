import PrimeCells
import Target

/-!
The moment hypotheses can be imposed on configurations of positions
alone. A finite geometric test supplies a successful prime or a high
last point. No distribution assumption on the unknown tails appears
in the schedule, including in its one-site lower bound.
-/

noncomputable section
namespace Cell251
open Finset Remote251

variable {Ω : Type} [Fintype Ω]

/-- At every node, bounds on finitely many weighted sums suffice. -/
inductive Schedule (ν : Ω → ℝ) (P : Ω → ℕ → ℕ → ℝ) (M : ℝ) :
    ℕ → (Ω → ℝ) → Box → ℕ → ℕ → Prop where
  | stop (μ : Ω → ℝ) (b : Box) (z A : ℕ) (pos : ∀ x, 0 ≤ μ x) :
      Schedule ν P M 0 μ b z A
  | step {n : ℕ} {μ : Ω → ℝ} {b : Box} {z A : ℕ} (q : Plan b) (w : Ω → ℕ → ℝ)
      (room : b.H ≤ A) (pos : ∀ x, 0 ≤ μ x) (wp : ∀ x t, z ≤ t → 0 ≤ w x t)
      (total : (∑ x, μ x) ≤ 1+tolerance) (many : (10:ℝ)^22*q.V ≤ q.S)
      (raw : ∀ j < A, Raw μ w q (z+j))
      (test : ∀ j < A, ∀ s < q.S,
        (∃ f : Ω → ℝ, (∀ x, child μ w (z+j+s) x = ν x*f x) ∧ mass ν (fun x => (f x)^2) ≤ M) ∧
        1/50 ≤ mass (child μ w (z+j+s)) (fun x => P x q.D (z+j+s)))
      (near : ∀ j < A, ∀ s < q.S, Schedule ν P M n
        (child μ w (z+j+s)) q.next (z+j+s+q.D) q.D)
      (far : ∀ j < A, ∀ s < q.S, Schedule ν P M n
        (child μ w (z+j+s)) q.next (z+j+s+q.E) q.E) :
      Schedule ν P M (n+1) μ b z A

theorem assemble {ν μ : Ω → ℝ} {P : Ω → ℕ → ℕ → ℝ} {M : ℝ}
    {n : ℕ} {b : Box} {z A : ℕ} (v : Ω → Data) (goal : Ω → ℕ → ℝ)
    (link : ∀ x D t, P x D t ≤ flag (high (v x) t 1 (10*D)) + goal x t)
    (schedule : Schedule ν P M n μ b z A) :
    Checks v ν goal M n μ b z A := by
  induction schedule with
  | stop μ b z A pos => exact Checks.stop _ _ _ _ pos
  | @step n μ b z A q w room pos wp total many raw test _ _ ihD ihE =>
    have ap : 0 < A := by exact_mod_cast b.positive.trans_le room
    refine Checks.step q w room (of_raw μ w q z A pos wp total ap many raw) ?_ ihD ihE
    intro j hj s hs
    obtain ⟨f,success⟩ := test j hj s hs
    refine ⟨f,?_⟩
    have nonneg (x : Ω) : 0 ≤ child μ w (z+j+s) x :=
      mul_nonneg (pos x) (wp x _ (by omega))
    have u := mass_mono nonneg (fun x => link x q.D (z+j+s))
    rw [mass_plus] at u
    exact success.trans u

/-- All locations and the target interval use the same normalized units. -/
def Pattern (v : Data) (s : Finset ℕ) (a δ : ℝ) (D t : ℕ) : Prop :=
  ∃ i ∈ s, ∃ r m : ℕ, i ∈ row v t 1 ∧ i+r+1+m ∈ row v t 1 ∧
    v.x (i+r)-v.x i ≤ δ/4 ∧
    (2:ℝ)^(r+1)*(a-δ) < v.x (i+r+1)-v.x (i+r) ∧
    v.x (i+r+1+m)-v.x (i+r) ≤ (2:ℝ)^(r+1)*(a+δ/4) ∧
    10*(D:ℝ) ≤ δ/2*2^(r+1+m)

def detector (v : Data) (s : Finset ℕ) (a δ : ℝ) (D t : ℕ) : ℝ := by
  classical
  exact if Pattern v s a δ D t then 1 else 0

def selected (h : ℕ) (s : Finset ℕ) (a δ : ℝ) :=
  s.filter (fun i => a-δ < G i/h ∧ G i/h < a+δ)

theorem position_link (X h N : ℕ) (hp : 0 < h) (s : Finset ℕ) (a δ : ℝ)
    (x : Fin X) (D t : ℕ) :
    detector (primes X h N hp x) s a δ D t ≤
      flag (high (primes X h N hp x) t 1 (10*D)) + hit X h N hp (selected h s a δ) x t := by
  classical
  let v := primes X h N hp x
  let A := high v t 1 (10*D)
  let B := (row v t 1).filter (fun i => i ∈ selected h s a δ)
  change detector v s a δ D t ≤ flag A + flag B
  unfold detector
  split_ifs with ok
  · obtain ⟨i,hi,r,m,start,stop,narrow,long,near,level⟩ := ok
    rcases Scales251.target_or_large v.ok i r m a δ narrow long near with good|huge
    · have hB : B.Nonempty := ⟨i,mem_filter.mpr ⟨start,mem_filter.mpr ⟨hi,good⟩⟩⟩
      rw [flag_one _ hB]
      exact le_add_of_nonneg_left (flag_bounds A).1
    · have hA : A.Nonempty := ⟨_,mem_filter.mpr ⟨stop,level.trans huge⟩⟩
      rw [flag_one _ hA]
      exact le_add_of_nonneg_right (flag_bounds B).1
  · exact add_nonneg (flag_bounds A).1 (flag_bounds B).1

theorem target_frequency (X h N c : ℕ) (xp : 0 < X) (hp : 0 < h) (s : Finset ℕ)
    (a δ : ℝ) (b : Box) (A : ℕ) (ap : 0 < A) (M : ℝ) (mp : 0 < M)
    (budget : Predictor251.span 0 N c ≤ 10*X)
    (tests : Schedule (origins X) (fun x => detector (primes X h N hp x) s a δ)
      M 200000 (origins X) b 0 A) :
    (X:ℝ) < 10000*M*h*(selected h s a δ).card :=
  prime_frequency X h N c xp hp _ b A ap M mp budget
    (assemble (primes X h N hp) _ (position_link X h N hp s a δ) tests)

#print axioms Cell251.assemble
#print axioms Cell251.position_link
#print axioms Cell251.target_frequency
end Cell251
