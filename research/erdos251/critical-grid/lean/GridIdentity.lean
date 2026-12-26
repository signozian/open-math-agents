import DyadicEscape

/-!
All masks ending by an input cut i have the same scaled terminal
error. This gives a simultaneous obstruction at an unedited digit
as well as an exact formula for the grid shift of a prefix.
-/
noncomputable section
namespace Limit251
open Finset Erase251 Remote251 Zero251

variable {n m d : ℕ} {A : Finset ℕ}

theorem normalized_word (A : Finset ℕ) (m : ℕ) :
    (2:ℝ)^(kept A m)*front A m = closed A m + (T m:ℝ) := by
  rw [front]
  field_simp

theorem trunc_identity (h : m ≤ 2*n) (s : A ⊆ range m) :
    2^(kept A m)*(front A m - truncated A (2*n)) = T (2*n)*radius (2*n-m) := by
  have l : A.card ≤ m := by simpa using card_le_card s
  have sub := s.trans (range_mono h)
  have p : kept A (2*n) = kept A m + (2*n-m) := by
    rw [kept_eq _ _ s,kept_eq _ _ sub]
    omega
  rw [stable_end s sub,split_tail,add_sub_cancel_left,p,pow_add,radius,mul_one_div]
  field_simp

theorem cut_error (h : m ≤ n) (s : A ⊆ range m)
    (cost : 16*d*cap n ≤ 2^n) :
    0 ≤ (d:ℝ)*(2^(kept A m)*(front A m-truncated A (2*n))) ∧
    (d:ℝ)*(2^(kept A m)*(front A m-truncated A (2*n))) ≤ 1/16 := by
  rw [trunc_identity (h.trans (by omega : n ≤ 2*n)) s]
  have high : (d:ℝ)*cap n*radius n ≤ 1/16 := by
    have z : (16:ℝ)*d*cap n ≤ 2^n := by exact_mod_cast cost
    rw [radius,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [z]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (tail_height _).1 (radius_pos _).le),?_⟩
  apply le_trans _ high
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (cap_upper n) (Nat.cast_nonneg _))
    (radius_anti (by omega)) (radius_pos _).le (by positivity)

theorem original_near (s : A ⊆ range n)
    (cost : 16*d*cap n ≤ 2^n) (hit : Hit n d A) :
    ∃ a : ℤ, |2^n*((d:ℝ)*classicalTotal)-a| < 1/4 := by
  obtain ⟨z,hz⟩ := hit
  have x : (2:ℝ)^(kept A n) * |(d:ℝ)*truncated A (2*n)-z| ≤ 1/8 := by
    have r := hz.trans (div_le_div_of_nonneg_right (radius_anti (kept_small A n)) (by norm_num))
    rw [radius,div_right_comm] at r
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp r
  obtain ⟨l,u⟩ := cut_error le_rfl s cost
  refine ⟨(2:ℤ)^(kept A n)*z+d*(pre n:ℤ)-d*(closed A n:ℤ),?_⟩
  push_cast
  have c := normalized_word A n
  rw [T,← classicalTotal_eq] at c
  have t := mul_le_mul_of_nonneg_left
    (neg_le_abs ((d:ℝ)*truncated A (2*n)-z)) (by positivity : (0:ℝ) ≤ 2^(kept A n))
  have v := mul_le_mul_of_nonneg_left
    (le_abs_self ((d:ℝ)*truncated A (2*n)-z)) (by positivity : (0:ℝ) ≤ 2^(kept A n))
  rw [abs_lt]
  constructor <;> linarith only [l,u,x,t,v,congrArg (fun y : ℝ => d*y) c]

end Limit251
#print axioms Limit251.normalized_word
#print axioms Limit251.trunc_identity
#print axioms Limit251.cut_error
#print axioms Limit251.original_near
