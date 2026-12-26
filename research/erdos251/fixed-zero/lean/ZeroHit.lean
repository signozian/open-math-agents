import FrontBounds

/-!
Finite masks are tested against the single grid of multiples of 1/d.
The allowed radius uses the number of input labels in the first half.
-/
noncomputable section
namespace Zero251
open Finset Remote251 Erase251

structure Safe (n k b d : ℕ) : Prop where
  positive : 0 < d
  omit_one : 0 < k
  depth : 0 < b
  space : b+k ≤ n
  height : 16*d*cap n ≤ 2^b
  cost : 128*b^2*k ≤ n

def Hit (n d : ℕ) (A : Finset ℕ) :=
  ∃ z : ℤ, |(d:ℝ)*truncated A (2*n) - z| ≤ radius n / 8

def early (n : ℕ) (A : Finset ℕ) := A.filter (· < n)

def sample (n k d : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (powersetCard k (range (2*n))).filter
    (fun A => (early n A).Nonempty ∧ Hit n d A)

variable {A : Finset ℕ} {n k b d : ℕ}

theorem mem_sample :
    A ∈ sample n k d ↔ (A ⊆ range (2*n) ∧ A.card = k) ∧
      (early n A).Nonempty ∧ Hit n d A := by
  classical
  simp only [sample,mem_filter,mem_powersetCard]

theorem Safe.grid (s : Safe n k b d) :
    d * (cap n:ℝ) * radius b ≤ 1/16 := by
  have a : (16:ℝ)*d*cap n ≤ 2^b := by exact_mod_cast s.height
  rw [radius,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [a]

theorem Safe.discount (s : Safe n k b d) {r j : ℕ} (le : r+b ≤ j) :
    d * ((cap n:ℝ) * radius j) ≤ radius r/16 := by
  have a := mul_le_mul_of_nonneg_left (radius_anti le)
    (by positivity : 0 ≤ (d:ℝ)*cap n)
  rw [radius_sum] at a
  linarith only [a,mul_le_mul_of_nonneg_left s.grid (radius_pos r).le]

theorem Safe.terminal_discount (s : Safe n k b d) (ha : A ⊆ range (2*n))
    (hc : A.card = k) : (d:ℝ)*(front A (2*n) - truncated A (2*n)) ≤ radius n/16 := by
  refine (mul_le_mul_of_nonneg_left (stop_cap A n).2 (Nat.cast_nonneg d)).trans ?_
  apply s.discount
  rw [kept_eq _ _ ha,hc]
  have := s.space
  omega

theorem Safe.near (s : Safe n k b d) (h : A ∈ sample n k d) :
    ∃ z : ℤ, |(d:ℝ)*front A (2*n) - z| ≤ radius n/4 := by
  obtain ⟨⟨ha,hc⟩,_,z,hz⟩ := mem_sample.mp h
  have u := s.terminal_discount ha hc
  have l := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (stop_cap A n).1
  obtain ⟨xl,xu⟩ := abs_le.mp hz
  refine ⟨z,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [xl,xu,l,u,radius_pos n]

end Zero251
#print axioms Zero251.Safe.grid
#print axioms Zero251.Safe.discount
#print axioms Zero251.Safe.near
