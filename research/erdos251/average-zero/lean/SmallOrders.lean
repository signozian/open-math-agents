import UniformAverage

/-!
If the full sum is irrational, every fixed common multiple of the
small denominators eventually excludes all bounded omission orders.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

open Filter

variable {d n : ℕ} {A : Finset ℕ}

theorem scaled_aim (d n : ℕ) (A : Finset ℕ) :
    |(d:ℝ)*truncated A (2*n)-d*aim n A| ≤ d*(radius n/4) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (close_aim n A) (Nat.cast_nonneg _)

theorem bounded_gone (hd : 0 < d) (hx : Irrational classicalTotal) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ range n → A.card ≤ r → ¬first n A ∣ d := by
  obtain ⟨ε,he,out⟩ := order_margin hd hx r
  filter_upwards [(loss_limit d).eventually_lt_const he] with n l
  intro A s ha v
  obtain ⟨z,eq⟩ := (aim_cleared n A).scale v
  have u : A ⊆ range (2*n) := s.trans (range_mono (by omega))
  have t := out A ha (2*n) u z
  have b : n ≤ kept A (2*n) := by
    have e : A.card ≤ n := by simpa using card_le_card s
    rw [kept_eq _ _ u]
    omega
  have q := scaled_aim d n A
  rw [eq] at q
  obtain ⟨lo,hi⟩ := stop_cap A n
  have p := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) lo
  have w := mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_left (radius_anti b) (Nat.cast_nonneg _))) (Nat.cast_nonneg (α:=ℝ) d)
  have m : (1:ℝ) ≤ cap n := by exact_mod_cast (show 1 ≤ cap n from Nat.succ_le_of_lt (by unfold cap; positivity))
  have z' := mul_le_mul_of_nonneg_right m (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (radius_pos n).le)
  have c := abs_le.mp q
  unfold loss at l
  apply l.not_ge
  apply t.trans
  rw [abs_le]
  constructor <;> linarith only [z',p,w,c,radius_pos n,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (radius_pos n).le]

end Average251
#print axioms Average251.scaled_aim
#print axioms Average251.bounded_gone
