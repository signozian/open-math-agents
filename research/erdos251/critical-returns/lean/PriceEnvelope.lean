import OriginEnvelope

/-!
Zero-centered frequencies have the same sharp logarithmic
constant as the product bound. This requires no additive count
error even when a typical count is much smaller than one.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def LowPrice (x : ℝ) (C B : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ B → Separated C x n

def AllRadii (x : ℝ) (C B : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → M ≤ B → ∀ r : ℝ, 0 < r →
    (countZero x r M:ℝ) < M*((allowance C M:ℝ)*r)

variable {x r : ℝ} {C B M n : ℕ}

theorem room (p : 4 < C) (n : ℕ) : (4:ℝ) < allowance C n := by
  have h : C ≤ allowance C n :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact_mod_cast p.trans_le h

theorem Separated.hit (g : Separated C x n) (a : n ≤ M) (w : inside (n*x) r) :
    1 < (n:ℝ)*((allowance C M:ℝ)*r) := by
  obtain ⟨z,h⟩ := w
  have b : (allowance C n:ℝ) ≤ allowance C M := by exact_mod_cast price_mono C a
  have t := (g z).trans_le (mul_le_mul (mul_le_mul_of_nonneg_right b
    (Nat.cast_nonneg (α:=ℝ) n)) h (abs_nonneg _) (by positivity))
  rw [mul_left_comm,← mul_assoc]
  exact t

theorem LowPrice.frequencies (p : 4 < C) (g : LowPrice x C B) : AllRadii x C B := by
  intro M s u r v
  apply initial_envelope v.le (mul_lt_mul_of_pos_right (room p M) v) s
  intro n l k f
  exact Separated.hit (g n l (k.trans u)) k f

theorem lower_count (s : 0 < n) (v : inside (n*x) r) : 1 ≤ (countZero x r n:ℝ) := by
  have k : 1 ≤ countZero x r n := card_pos.mpr
    ⟨n,mem_filter.mpr ⟨mem_Icc.mpr ⟨s,le_rfl⟩,v⟩⟩
  exact_mod_cast k

theorem price_iff (x : ℝ) (B : ℕ) (p : 4 < C) :
    LowPrice x C B ↔ AllRadii x C B := by
  refine ⟨LowPrice.frequencies p,?_⟩
  intro a n s l z
  by_cases e : (n:ℝ)*x-z=0
  · have b := room p n
    have c : 0 < (allowance C n:ℝ) := by linarith
    let t : ℝ := 1/((n:ℝ)*allowance C n)
    have y : 0 < t := by unfold t;positivity
    have f : 1 < (n:ℝ)*((allowance C n:ℝ)*t) :=
      lt_of_le_of_lt (lower_count s (x:=x) ⟨z,by rw [e,abs_zero];exact y.le⟩) (a n s l t y)
    rw [← mul_assoc,show (n:ℝ)*allowance C n*t=1 by unfold t;field_simp] at f
    exact (lt_irrefl _ f).elim
  have u := a n s l _ (abs_pos.mpr e)
  rw [mul_left_comm,← mul_assoc] at u
  exact lt_of_le_of_lt (lower_count s (x:=x) ⟨z,le_rfl⟩) u

end Return251
#print axioms Return251.room
#print axioms Return251.Separated.hit
#print axioms Return251.LowPrice.frequencies
#print axioms Return251.lower_count
#print axioms Return251.price_iff
