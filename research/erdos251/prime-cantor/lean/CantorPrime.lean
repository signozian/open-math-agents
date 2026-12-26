import DiscountTail

/-!
Prime Cantor series with integral ratios. The comparison is uniform
over ratios at least two, without an ordering requirement.
-/
noncomputable section
namespace Exit251
open Remote251 Finset

def Valid (q : ℕ → ℕ) : Prop := ∀ i, 2 ≤ q i

def product (q : ℕ → ℕ) (n j : ℕ) : ℝ :=
  ∏ k ∈ range j, (q (n+k) : ℝ)

def summand (q : ℕ → ℕ) (n j : ℕ) : ℝ :=
  (p (n+j):ℝ) / product q n (j+1)

def tail (q : ℕ → ℕ) (n : ℕ) : ℝ := ∑' j : ℕ, summand q n j

variable {q : ℕ → ℕ}

theorem prod_ge (hq : Valid q) (n j : ℕ) : 2^j ≤ product q n j := by
  induction j with
  | zero => simp [product]
  | succ j ih =>
    have h : (2:ℝ) ≤ q (n+j) := by exact_mod_cast hq _
    unfold product at *
    rw [prod_range_succ,pow_succ]
    exact mul_le_mul ih h (by norm_num) (by apply le_trans _ ih; positivity)

theorem prod_pos (hq : Valid q) (n j : ℕ) : 0 < product q n j :=
  lt_of_lt_of_le (by positivity) (prod_ge hq n j)

theorem first (q : ℕ → ℕ) (n j : ℕ) :
    product q n (j+1) = (q n:ℝ) * product q (n+1) j := by
  unfold product
  rw [Nat.add_comm j,prod_range_add]
  simp [Nat.add_assoc]

theorem small (hq : Valid q) (n j : ℕ) :
    summand q n j ≤ Semi251.term p n j := by
  unfold summand Semi251.term
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (prod_ge hq n _)

theorem conv (hq : Valid q) (n : ℕ) : Summable (summand q n) :=
  Summable.of_nonneg_of_le
    (fun j => div_nonneg (Nat.cast_nonneg _) (prod_pos hq n (j+1)).le)
    (small hq n) (Semi251.converges (a := p) (fun _ => le_rfl) n)

theorem enclosure (hq : Valid q) (n : ℕ) :
    0 ≤ tail q n ∧ tail q n ≤ Semi251.cap n := by
  have hp : Semi251.Below p := fun _ => le_rfl
  exact ⟨tsum_nonneg fun j => div_nonneg (Nat.cast_nonneg _) (prod_pos hq n (j+1)).le,
    ((conv hq n).tsum_le_tsum (small hq n) (Semi251.converges hp n)).trans
      (Semi251.enclosed hp n).2⟩

theorem step (hq : Valid q) (n : ℕ) :
    tail q (n+1) = q n * tail q n - p n := by
  have pos : (0:ℝ) < q n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hq n)
  have z : summand q n 0 = (p n:ℝ) / q n := by simp [summand,product]
  have rest : (fun j => summand q n (j+1)) =
      (fun j => summand q (n+1) j / q n) := by
    funext j
    unfold summand
    rw [first q n (j+1),div_div,mul_comm (q n:ℝ),
      show n+(j+1)=n+1+j by omega]
  have e := (conv hq n).tsum_eq_zero_add
  rw [z,rest,tsum_div_const,← add_div] at e
  unfold tail
  have e' := (eq_div_iff pos.ne').mp e
  linarith only [e']

theorem constant_two : tail (fun _ => 2) 0 = classicalTotal := by
  simp [tail,summand,product,classicalTotal]

end Exit251
#print axioms Exit251.conv
#print axioms Exit251.enclosure
#print axioms Exit251.step
#print axioms Exit251.constant_two
