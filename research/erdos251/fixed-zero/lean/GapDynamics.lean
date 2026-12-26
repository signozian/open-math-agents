import GridState

/-!
In integer coordinates a skipped prime keeps the absolute state
fixed. A retained prime increases it by the entire current height.
-/
namespace Zero251
open Remote251 Erase251 Finset

noncomputable def height (A : Finset ℕ) (d : ℕ) (z : ℤ) (i : ℕ) :=
  (state A d z i - (d:ℤ)*p i).toNat

noncomputable def price (A : Finset ℕ) (d : ℕ) (z : ℤ) (i : ℕ) :=
  if i ∈ A then 0 else height A d z i

variable {A : Finset ℕ} {d n i P : ℕ} {z : ℤ}

theorem state_decomp (h : baseline A d n P z) (le : i ≤ n) :
    state A d z i = (d:ℤ)*p i + (height A d z i:ℤ) := by
  unfold height
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (h i le).1)]
  ring

theorem state_price (h : baseline A d n P z) (hi : i < n) :
    state A d z (i+1) - state A d z i = (price A d z i:ℤ) := by
  rw [state_step,price]
  split
  · simp
  · linarith only [state_decomp h hi.le]

theorem gap_step (h : baseline A d n P z) (hi : i < n) :
    height A d z (i+1) + d*g i = height A d z i + price A d z i := by
  have a := state_price h hi
  rw [state_decomp h hi,state_decomp h hi.le] at a
  have eq : (g i:ℤ) = (p (i+1):ℤ)-p i :=
    Int.natCast_sub (p_strictMono.monotone (by omega))
  have c : (height A d z (i+1):ℤ) + d*(g i:ℤ) = height A d z i + (price A d z i:ℤ) := by
    rw [eq]
    linarith only [a]
  exact_mod_cast c

theorem price_budget (h : baseline A d n P z) :
    ∑ i ∈ range n, price A d z i ≤ d*P := by
  have a := sum_congr (s₁ := range n) rfl (fun i hi => state_price h (mem_range.mp hi))
  rw [sum_range_sub] at a
  have z0 : 0 ≤ state A d z 0 := (by positivity : (0:ℤ) ≤ (d:ℤ)*p 0).trans
    (h 0 (by omega)).1
  have q : ∑ i ∈ range n, (price A d z i:ℤ) ≤ (d:ℤ)*P := by
    rw [← a]
    exact (sub_le_self _ z0).trans (h n le_rfl).2
  exact_mod_cast q

end Zero251
#print axioms Zero251.gap_step
#print axioms Zero251.price_budget
