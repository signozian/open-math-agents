import Transfer

/-!
Derive the averaged moment conditions at a test from individual
one-cell and two-cell estimates. The cross terms involve only distinct
cells. The measure can already contain all the preceding weights.
-/

noncomputable section
namespace Cell251
open Finset
variable {Ω : Type} [Fintype Ω] {b : Box}

def tolerance : ℝ := 1/10^22

def Raw (μ : Ω → ℝ) (w : Ω → ℕ → ℝ) (q : Plan b) (z : ℕ) : Prop :=
  (∀ i < q.S, 1-tolerance ≤ mass μ (fun x => w x (z+i))) ∧
  (∀ i < q.S, mass μ (fun x => (w x (z+i))^2) ≤ q.V) ∧
  (∀ i < q.S, ∀ j < q.S, i ≠ j →
    mass μ (fun x => w x (z+i)*w x (z+j)) ≤ 1+tolerance)

theorem product_mean (R : ℕ) (f g : ℕ → ℝ) :
    avg R f * avg R g = avg R (fun i => avg R (fun j => f i*g j)) := by
  simp only [avg,← Finset.mul_sum,← Finset.sum_div,← Finset.sum_mul]
  ring

theorem one_shift (μ : Ω → ℝ) (w : Ω → ℕ → ℝ) (q : Plan b) (z : ℕ)
    (raw : Raw μ w q z) (many : (10:ℝ)^22*q.V ≤ q.S) :
    mass μ (fun x => (avg q.S (fun i => w x (z+i)))^2) ≤ 1+2*tolerance := by
  have sp : 0 < (q.S:ℝ) := by exact_mod_cast q.shift
  have bound (i : ℕ) (hi : i < q.S) :
      avg q.S (fun j => mass μ (fun x => w x (z+i) * w x (z+j))) ≤
        1+tolerance+q.V/q.S := by
    have major (j : ℕ) (hj : j ∈ range q.S) :
        mass μ (fun x => w x (z+i) * w x (z+j)) ≤
          1+tolerance+if i=j then q.V else 0 := by
      split_ifs with same
      · subst j
        simp only [← sq]
        have := raw.2.1 i hi
        unfold tolerance
        linarith
      · rw [add_zero]
        exact raw.2.2 i hi j (mem_range.mp hj) same
    have s := sum_le_sum major
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq,
       if_pos (mem_range.mpr hi)] at s
    rw [avg,div_le_iff₀ sp,add_mul,div_mul_cancel₀ _ sp.ne',mul_comm (1+tolerance)]
    exact s
  simp only [sq,product_mean,mass_average]
  have small : q.V/(q.S:ℝ) ≤ tolerance := by
    rw [div_le_iff₀ sp,tolerance]
    linarith only [many]
  exact (avg_le q.shift bound).trans (by linarith)

theorem variance_bound (μ : Ω → ℝ) (w : Ω → ℕ → ℝ) (q : Plan b) (z : ℕ)
    (raw : Raw μ w q z) (many : (10:ℝ)^22*q.V ≤ q.S)
    (total : (∑ x, μ x) ≤ 1+tolerance) :
    mass μ (fun x => (avg q.S (fun s => w x (z+s)) - 1)^2) ≤ 1/(10:ℝ)^20 := by
  let f (x : Ω) := avg q.S (fun s => w x (z+s))
  have h : 1-tolerance ≤ mass μ f := by
    unfold f
    rw [mass_average]
    exact avg_lower q.shift raw.1
  have id : mass μ (fun x => (f x - 1)^2) =
      mass μ (fun x => f x^2) - 2*mass μ f + (∑ x, μ x) := by
    unfold mass
    rw [Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  have pos := one_shift μ w q z raw many
  change mass μ (fun x => f x^2) ≤ _ at pos
  change mass μ (fun x => (f x-1)^2) ≤ _
  rw [id]
  unfold tolerance at *
  linarith only [pos,h,total]

theorem of_raw (μ : Ω → ℝ) (w : Ω → ℕ → ℝ) (q : Plan b) (z A : ℕ)
    (pos : ∀ x, 0 ≤ μ x) (wp : ∀ x t, z ≤ t → 0 ≤ w x t)
    (total : (∑ x, μ x) ≤ 1+tolerance) (ap : 0 < A)
    (many : (10:ℝ)^22*q.V ≤ q.S) (raw : ∀ a < A, Raw μ w q (z+a)) :
    Moments μ w q z A := by
  refine ⟨pos,?_,wp,?_,?_⟩
  · exact total.trans (by norm_num [tolerance])
  · unfold meanSquare
    rw [mass_average]
    apply avg_le ap
    intro a ha
    rw [mass_average]
    exact avg_le q.shift (raw a ha).2.1
  · unfold varianceCost
    rw [mass_average]
    exact avg_le ap (fun i hi => variance_bound _ _ q _ (raw i hi) many total)

#print axioms Cell251.one_shift
#print axioms Cell251.variance_bound
#print axioms Cell251.of_raw
end Cell251
