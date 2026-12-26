import FlatGrowth
import ResiduePath

/-!
Produce the nonnegative integer states from a rational Cantor sum on
a local block of constant ratios. The reserve hypothesis involves only
a further prime and the length of the block.
-/
noncomputable section
namespace Exit251
open Remote251 Finset
variable {q : ℕ → ℕ} {B n k d : ℕ}

theorem to_states (hq : Valid q) (int : Integral q d)
    (flat : Flat q B n k) (pos : ∀ i ≤ k, 0 < carry q B (n+i)) :
    ∃ y : ℕ → ℕ, (∀ i ≤ k, (y i:ℝ) = d*carry q B (n+i)) ∧
      Path B d k y (fun i => g (n+i)) := by
  choose z hz using fun j => carry_integral hq int (n+j) B
  let y (i : ℕ) := (z i).toNat
  have eq (i : ℕ) (hi : i ≤ k) : (y i:ℝ) = d*carry q B (n+i) := by
    have hp : 0 ≤ (z i:ℝ) := by
      rw [← hz]
      exact mul_nonneg (Nat.cast_nonneg _) (pos i hi).le
    have hz' : 0 ≤ z i := by exact_mod_cast hp
    rw [hz]
    exact_mod_cast Int.toNat_of_nonneg hz'
  refine ⟨y,eq,?_⟩
  intro i hi
  have e : (y (i+1):ℝ) + d * (g (n+i):ℝ) = B*(y i:ℝ) := by
    rw [eq (i+1) hi, eq i hi.le, ← Nat.add_assoc, carry_step hq (flat i hi)]
    ring
  exact_mod_cast e

theorem reserve (hq : Valid q) (hb : 2 ≤ B) (l : ℕ)
    (flat : Flat q B n (k+(l+1))) (room : (p (n+(k+(l+1))):ℝ) < (B:ℝ)^l) :
    ∀ i ≤ k, 0 < carry q B (n+i) := by
  intro i hi
  apply positive hq hb (flat.cut i (l+1) (by omega))
  exact lt_of_le_of_lt (Nat.cast_le.mpr (p_strictMono.monotone (by omega))) room

theorem paid_once {y : ℕ → ℕ}
    (eq : ∀ i ≤ k, (y i:ℝ) = d*carry q B (n+i)) (hd : 0 < d) :
    (∑ i ∈ range (k+1), ((y i / d : ℕ):ℝ)) ≤
      ∑ i ∈ range (k+1), carry q B (n+i) := by
  apply sum_le_sum
  intro i hi
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  refine (Nat.cast_div_le (m := y i) (n := d)).trans ?_
  rw [eq i (Nat.le_of_lt_succ (mem_range.mp hi)),mul_div_cancel_left₀ _ h.ne']

end Exit251
#print axioms Exit251.to_states
#print axioms Exit251.reserve
#print axioms Exit251.paid_once
