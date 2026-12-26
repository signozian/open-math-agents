import ProductLayers

/-!
The first omitted layer dominates the full remainder on the unit
circle. Its expectation under a product law has a factorial gain.
-/
noncomputable section
namespace Report251
open Finset
variable {ι : Type*}

theorem layer_pos (S : Finset ι) (f : ι → ℝ) (k : ℕ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ layer S f k := sum_nonneg fun _ _ => prod_nonneg fun i _ => hf i

theorem charge_layer (S : Finset ι) (f : ι → ℝ) (k : ℕ) (hf : ∀ i, 0 ≤ f i) :
    (k+1:ℝ) * layer S f (k+1) ≤ (∑ i ∈ S, f i)*layer S f k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simp
  | @insert i S hi ih =>
    rw [layer_insert hi,sum_insert hi]
    cases k with
    | zero =>
      have u := ih 0
      simp only [Nat.cast_zero,layer_zero] at u ⊢
      linarith
    | succ k =>
      rw [layer_insert hi,Nat.cast_succ]
      have u := ih (k+1)
      rw [Nat.cast_succ] at u
      have v := mul_le_mul_of_nonneg_left (ih k) (hf i)
      have p := mul_nonneg (sq_nonneg (f i)) (layer_pos S f k hf)
      linarith only [u,v,p]

theorem factorial_layer (S : Finset ι) (f : ι → ℝ) (k : ℕ) (hf : ∀ i, 0 ≤ f i) :
    (k.factorial:ℝ) * layer S f k ≤ (∑ i ∈ S, f i)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := mul_le_mul_of_nonneg_left (charge_layer S f k hf)
      (Nat.cast_nonneg (α := ℝ) k.factorial)
    have b := mul_le_mul_of_nonneg_left ih (sum_nonneg (s := S) fun i _ => hf i)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ']
    linarith only [a,b]

theorem unit_remainder (S : Finset ι) (f : ι → ℂ) (k : ℕ)
    (unit : ∀ i, ‖1+f i‖ = 1) :
    ‖(∏ i ∈ S, (1+f i)) - startLayers S f k‖ ≤ layer S (fun i => ‖f i‖) k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [startLayers]
    | succ k => simp [startLayers,sum_range_succ']
  | @insert i S hi ih =>
    cases k with
    | zero => simp [startLayers,norm_prod,unit]
    | succ k =>
      let z := ∏ j ∈ S, (1+f j)
      have e : (1+f i)*z - (startLayers S f (k+1) + f i*startLayers S f k) =
          (z-startLayers S f (k+1)) + f i*(z-startLayers S f k) := by ring
      rw [prod_insert hi,start_insert hi,layer_insert hi,e]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add (ih (k+1)) (mul_le_mul_of_nonneg_left (ih k) (norm_nonneg _))

end Report251
#print axioms Report251.charge_layer
#print axioms Report251.factorial_layer
#print axioms Report251.unit_remainder
