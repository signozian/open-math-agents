import Amplification

/-!
An integer numerator for a translated block of labels. The center is
always zero. The radius is specified in units of the last numerator.
-/
noncomputable section
namespace Info251
open Remote251 Erase251

def horner (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m+1 => 2 * horner x m + x m

def Gate (x : ℕ → ℤ) (m d H : ℕ) : Prop :=
  ∃ q : ℤ, |(d:ℤ) * horner x m - 2^m*q| ≤ (d:ℤ)*H

def offsets (i : ℕ) (u : ℤ) (j : ℕ) : ℤ := (p (i+j):ℤ) - u

variable {x y : ℕ → ℤ} {m d H i : ℕ} {u z : ℤ}

theorem agree_prefix (h : ∀ j < m, x j = y j) :
    horner x m = horner y m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [horner,horner,ih (fun j hj => h j (by omega)),h m (by omega)]

theorem horner_shift (x : ℕ → ℤ) (m : ℕ) (u : ℤ) :
    horner (fun j => x j - u) m = horner x m - (2^m-1)*u := by
  induction m with
  | zero => simp [horner]
  | succ m ih => rw [horner,horner,ih,pow_succ]; ring

theorem window_exact (i m : ℕ) (u : ℤ) :
    (2:ℝ)^m*(T i-u) = horner (offsets i u) m + (T (i+m)-u) := by
  induction m with
  | zero => simp [horner]
  | succ m ih =>
    rw [pow_succ',mul_assoc,ih,horner,offsets,← Nat.add_assoc,orig]
    push_cast
    ring

theorem integral_at_cut (h : (d:ℝ)*classicalTotal = z) (i : ℕ) :
    ∃ b : ℤ, (d:ℝ)*T i = b := by
  refine ⟨(2:ℤ)^i*z - d*(pre i:ℤ), ?_⟩
  rw [T,← classicalTotal_eq]
  push_cast
  rw [← h]
  ring

theorem gate_forced (h : (d:ℝ)*classicalTotal = z)
    (copy : ∀ j < m, x j = offsets i u j)
    (small : |T (i+m) - u| ≤ H) : Gate x m d H := by
  obtain ⟨b,hb⟩ := integral_at_cut h i
  refine ⟨b - d*u, ?_⟩
  rw [agree_prefix copy]
  have eq : (d:ℝ) * horner (offsets i u) m - 2^m*((b:ℝ) - d*u) =
      -((d:ℝ)*(T (i+m) - u)) := by
    rw [← hb]
    linear_combination -(d:ℝ) * window_exact i m u
  have cost : |(d:ℝ) * horner (offsets i u) m - 2^m*((b:ℝ) - d*u)| ≤ (d:ℝ)*H := by
    rw [eq,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
    exact mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)
  exact_mod_cast cost

end Info251
#print axioms Info251.window_exact
#print axioms Info251.gate_forced
