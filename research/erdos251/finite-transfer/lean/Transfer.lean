import Integrate

/-!
Finite transfer from moment estimates and a local success test to a
positive unweighted frequency. All shifts live on the original sample
space. The same leaf can be reached along different paths.
-/

noncomputable section
namespace Cell251
open Finset
variable {Ω : Type} [Fintype Ω]

/-- A success is accounted for by a high mark or the desired event.
The likelihood under the current tilt is square-integrable against ν. -/
def LocalTest (v : Ω → Data) (ν : Ω → ℝ) (hit : Ω → ℕ → ℝ) (M : ℝ)
    {b : Box} (q : Plan b) (μ : Ω → ℝ) (t : ℕ) : Prop :=
  (∃ f : Ω → ℝ, (∀ x, μ x=ν x*f x) ∧ mass ν (fun x => (f x)^2) ≤ M) ∧
  1/50 ≤ mass μ (fun x => signal (v x) q t)+mass μ (fun x => hit x t)

/-- The finite list of moment estimates required along each history.
All descendants use cells strictly to the right of the current test. -/
inductive Checks (v : Ω → Data) (ν : Ω → ℝ) (hit : Ω → ℕ → ℝ) (M : ℝ) :
    ℕ → (Ω → ℝ) → Box → ℕ → ℕ → Prop where
  | stop (μ : Ω → ℝ) (b : Box) (z A : ℕ) (pos : ∀ x, 0 ≤ μ x) :
      Checks v ν hit M 0 μ b z A
  | step {n : ℕ} {μ : Ω → ℝ} {b : Box} {z A : ℕ} (q : Plan b) (w : Ω → ℕ → ℝ)
      (room : b.H ≤ A) (mom : Moments μ w q z A)
      (test : ∀ j < A, ∀ s < q.S,
        LocalTest v ν hit M q (child μ w (z+j+s)) (z+j+s))
      (near : ∀ j < A, ∀ s < q.S, Checks v ν hit M n
        (child μ w (z+j+s)) q.next (z+j+s+q.D) q.D)
      (far : ∀ j < A, ∀ s < q.S, Checks v ν hit M n
        (child μ w (z+j+s)) q.next (z+j+s+q.E) q.E) :
      Checks v ν hit M (n+1) μ b z A

theorem expectation_lower (v : Ω → Data) (ν : Ω → ℝ) (hit : Ω → ℕ → ℝ) (M : ℝ)
    (pm : 0 < M) (pn : ∀ x, 0 ≤ ν x) (bounds : ∀ x t, 0 ≤ hit x t ∧ hit x t ≤ 1)
    (low : ∀ t : ℕ, mass ν (fun x => hit x t) ≤ 1/(10000*M))
    {n : ℕ} {μ : Ω → ℝ} {b : Box} {z A : ℕ}
    (tests : Checks v ν hit M n μ b z A) (depth : n ≤ 200000) :
    (n:ℝ)/100000 ≤ expected μ v b z A := by
  induction tests with
  | stop μ b z A pos =>
    rw [Nat.cast_zero,zero_div,expected,mass]
    apply sum_nonneg
    intro x _
    exact mul_nonneg (pos x) (div_nonneg (sum_nonneg fun j _ =>
       (cost_bounds (v x) (z+j) b.L b.H).1) (by positivity))
  | @step n μ b z A q w room mom test _ _ ihD ihE =>
    have enough (j : ℕ) (hj : j < A) (s : ℕ) (hs : s < q.S) :
        402*((n:ℝ)/100000)+1/100 ≤
          mass μ (fun x => w x (z+j+s)*output (v x) q (z+j+s)) := by
      obtain ⟨⟨f,df,sq⟩,high⟩ := test j hj s hs
      have small := rare ν (child μ w (z+j+s)) (fun x => hit x (z+j+s)) M pn pm
        (low _) (fun x => bounds x _) f df sq
      rw [child_identity]
      linarith only [high,small,ihD j hj s hs (by omega),ihE j hj s hs (by omega)]
    have low0 := lower_average μ v w q z A room _ enough
    have result := low0.trans (integrated μ v w q z A room mom)
    unfold coeff at result
    have cap : (n:ℝ) ≤ 200000 := by exact_mod_cast (show n ≤ 200000 by omega)
    rw [Nat.cast_succ]
    linarith only [result,cap]

theorem finite_transfer (v : Ω → Data) (ν : Ω → ℝ) (hit : Ω → ℕ → ℝ) (M : ℝ)
    (pm : 0 < M) (pn : ∀ x, 0 ≤ ν x) (bounds : ∀ x t, 0 ≤ hit x t ∧ hit x t ≤ 1)
    (b : Box) (A : ℕ)
    (root : expected ν v b 0 A ≤ 3/2) (tests : Checks v ν hit M 200000 ν b 0 A) :
    ∃ t : ℕ, 1/(10000*M) < mass ν (fun x => hit x t) := by
  by_contra! no
  have contra := (expectation_lower v ν hit M pm pn bounds no tests le_rfl).trans root
  norm_num at contra

def full (v : Data) (z L : ℕ) := ∑ i ∈ row v z L, v.u i

theorem first_moment (v : Data) (b : Box) (z : ℕ) :
    cost v z b.L b.H ≤ 1 + 400*(full v z b.L/b.H) := by
  have pp := b.positive
  have compare : flag (high v z b.L b.H) ≤ full v z b.L/b.H := by
    by_cases large : (high v z b.L b.H).Nonempty
    · rw [flag_one _ large,one_le_div pp]
      obtain ⟨i,hi⟩ := large
      obtain ⟨hi,le⟩ := mem_filter.mp hi
      exact le.trans (single_le_sum (f:=v.u) (fun j _ => v.ok.nonnegative j) hi)
    · rw [flag_zero _ large]
      exact div_nonneg (sum_nonneg fun j _ => v.ok.nonnegative j) pp.le
  unfold cost
  linarith only [compare,(flag_bounds (row v z b.L)).2]

theorem root_cost (v : Ω → Data) (ν : Ω → ℝ) (b : Box) (A : ℕ) (ap : 0 < A)
    (pn : ∀ x, 0 ≤ ν x) (unit : ∑ x, ν x = 1)
    (first : ∀ j < A, mass ν (fun x => full (v x) j b.L) ≤ 10*b.L) :
    expected ν v b 0 A ≤ 3/2 := by
  unfold expected blockCost
  rw [mass_average]
  apply avg_le ap
  intro j hj
  rw [Nat.zero_add]
  have up := mass_mono pn (fun x => first_moment (v x) b j)
  rw [mass_plus,mass_const,unit,mass_times,mass_divide] at up
  have small : mass ν (fun x => full (v x) j b.L)/b.H ≤ 1/800 := by
    rw [div_le_iff₀ b.positive]
    linarith only [first j hj,b.large,Nat.cast_nonneg (α:=ℝ) b.L]
  linarith only [up,small]

#print axioms Cell251.expectation_lower
#print axioms Cell251.finite_transfer
#print axioms Cell251.root_cost
end Cell251
