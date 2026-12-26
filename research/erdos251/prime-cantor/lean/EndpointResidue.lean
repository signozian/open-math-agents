import FinitePlateau

/-!
A quick necessary test for a code, suitable even when the prime block
is long. A single terminal residue can already exceed the entire budget.
-/
noncomputable section
namespace Exit251
open Remote251 Finset
variable {B d k n r : ℕ} {z : ℕ → ℕ} {H : ℝ}

def word (B n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => B * word B n j + g (n+j)

theorem word_two (n k : ℕ) : word 2 n k = Remote251.word n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [word,Remote251.word,ih]

def restored (B d r : ℕ) (z : ℕ → ℕ) (j : ℕ) :=
  d * z j + phase B d r j

theorem restore (h : ∀ i < k, z (i+1)+g (n+i) = B*z i+B*phase B d r i/d) :
    Path B d k (restored B d r z) (fun i => g (n+i)) := by
  intro i hi
  unfold restored
  rw [phase]
  calc
    _ = d * (z (i+1)+g (n+i)) + B*phase B d r i%d := by ring
    _ = B * (d*z i) + (d*(B*phase B d r i/d)+B*phase B d r i%d) := by
      rw [h i hi]
      ring
    _ = _ := by rw [Nat.div_add_mod]; ring

theorem folded {y : ℕ → ℕ} (st : Path B d k y (fun i => g (n+i))) :
    y k+d*word B n k = B^k*y 0 := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    have a := st k (Nat.lt_succ_self k)
    have b := ih (fun i hi => st i (by omega))
    rw [word,pow_succ']
    calc
      _ = y (k+1)+d*g (n+k) + B*(d*word B n k) := by ring
      _ = _ := by rw [a,← mul_add,b,mul_assoc]

theorem end_test (hb : 2 ≤ B) (fit : Fits B d n k H) :
    ∃ y : ℕ, B^k ∣ y + d*word B n k ∧
    ((B:ℝ)-1)*y < (d:ℝ)*(H+((B:ℝ)-1)) := by
  obtain ⟨r,hr,z,code,paid⟩ := fit
  have st := restore code
  refine ⟨restored B d r z k,⟨_,folded st⟩,?_⟩
  have phase_lt : phase B d r k < d := by
    cases k with
    | zero => exact hr
    | succ j => exact Nat.mod_lt _ (by omega)
  have v : (z k:ℝ) ≤ ∑ i ∈ range (k+1), (z i:ℝ) :=
    single_le_sum (f := fun i => (z i:ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_self _))
  have b : 0 < (B:ℝ)-1 := by
    have h : (2:ℝ) ≤ B := by exact_mod_cast hb
    linarith
  have cost := (mul_le_mul_of_nonneg_left v b.le).trans paid
  have rem : (phase B d r k:ℝ) < d := by exact_mod_cast phase_lt
  unfold restored
  push_cast
  linarith only [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α := ℝ) d),
    mul_lt_mul_of_pos_left rem b]

end Exit251
#print axioms Exit251.word_two
#print axioms Exit251.restore
#print axioms Exit251.end_test
