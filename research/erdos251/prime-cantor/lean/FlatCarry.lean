import CantorPrime

/-!
An integral state attached to the actual variable-ratio tail.
The entire argument is local to a stretch of equal ratios.
-/
noncomputable section
namespace Exit251
open Remote251

def Flat (q : ℕ → ℕ) (B n k : ℕ) : Prop := ∀ i < k, q (n+i) = B
def carry (q : ℕ → ℕ) (B n : ℕ) : ℝ := ((B:ℝ)-1)*tail q n - p n
def Integral (q : ℕ → ℕ) (d : ℕ) : Prop := ∃ z : ℤ, (d:ℝ)*tail q 0 = z

variable {q : ℕ → ℕ} {B n k d : ℕ}

theorem Flat.cut (h : Flat q B n k) (j l : ℕ) (hj : j+l ≤ k) :
    Flat q B (n+j) l := by
  intro i hi
  rw [Nat.add_assoc]
  exact h _ (by omega)

theorem Flat.initial (h : Flat q B n k) (l : ℕ) (hl : l ≤ k) :
    Flat q B n l := fun i hi => h i (hi.trans_le hl)

theorem gap_real (i : ℕ) : (g i:ℝ) = p (i+1) - (p i:ℝ) := by
  unfold g
  exact Nat.cast_sub (p_strictMono.monotone (Nat.le_succ i))

theorem carry_step (hq : Valid q) (h : q n = B) :
    carry q B (n+1) = B*carry q B n - g n := by
  unfold carry
  rw [step hq,h,gap_real]
  ring

theorem carry_bound (hq : Valid q) (hb : 2 ≤ B) (i : ℕ) :
    -(p i:ℝ) ≤ carry q B i ∧ carry q B i ≤ B * Semi251.cap i := by
  obtain ⟨lo,hi⟩ := enclosure hq i
  have b : (2:ℝ) ≤ B := by exact_mod_cast hb
  unfold carry
  constructor
  · linarith only [mul_nonneg (show (0:ℝ) ≤ B-1 by linarith) lo]
  · linarith only [lo,Nat.cast_nonneg (α := ℝ) (p i),
      mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ B by positivity)]

theorem tail_integral (hq : Valid q) (h : Integral q d) (i : ℕ) :
    ∃ z : ℤ, (d:ℝ)*tail q i = z := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨q i*z-(d:ℤ)*p i,?_⟩
    rw [step hq]
    push_cast
    linear_combination (q i:ℝ) * hz

theorem carry_integral (hq : Valid q) (h : Integral q d) (i : ℕ) (b : ℕ) :
    ∃ z : ℤ, (d:ℝ)*carry q b i = z := by
  obtain ⟨z,hz⟩ := tail_integral hq h i
  refine ⟨((b:ℤ)-1)*z-(d:ℤ)*p i,?_⟩
  rw [carry]
  push_cast
  linear_combination ((b:ℝ)-1)*hz

end Exit251
#print axioms Exit251.carry_step
#print axioms Exit251.carry_bound
#print axioms Exit251.carry_integral
