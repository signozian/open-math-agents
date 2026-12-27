import OddRun

/-!
An unchanged suffix contributes the same integer to both Horner
numerators. Their parity is fixed once two letters have survived.
-/
noncomputable section
namespace Peak251
open Finset Remote251 Erase251

variable {A : Finset ℕ} {n : ℕ}

theorem extend_num (s : A ⊆ range n) (t : ℕ) :
    closed A (n+t) + 2^t*pre n = pre (n+t) + 2^t*closed A n := by
  induction t with
  | zero => simp [add_comm]
  | succ t ih =>
    have b : n+t ∉ A := fun h => by have := mem_range.mp (s h); omega
    rw [← Nat.add_assoc,closed,if_neg b,pre,pow_succ']
    linarith only [ih]

theorem kept_odd (h : 2 ≤ kept A n) : Odd (closed A n) := by
  induction n with
  | zero => simp [kept] at h
  | succ n ih =>
    by_cases s : n ∈ A
    · rw [kept,if_pos s] at h
      rw [closed,if_pos s]
      exact ih h
    · rw [kept,if_neg s] at h
      have base := size_eq A n
      have prime : (2:ℕ) < p n :=
        lt_of_le_of_lt (show 2 ≤ p 0 from (Nat.prime_nth_prime 0).two_le)
          (p_strictMono (by omega))
      have a : Odd (p n) := (Nat.prime_nth_prime n).odd_of_ne_two prime.ne'
      rw [closed,if_neg s]
      obtain ⟨u,hu⟩ := a
      exact ⟨closed A n+u,by omega⟩

theorem unedited_odd (h : 2 ≤ n) : Odd (pre n) := by
  have a : closed ∅ n = pre n := by
    clear h
    induction n with
    | zero => rfl
    | succ i ih => simp [closed,pre,ih]
  rw [← a]
  exact kept_odd (by simpa only [Zero251.bare_length] using h)

end Peak251
#print axioms Peak251.extend_num
#print axioms Peak251.kept_odd
#print axioms Peak251.unedited_odd
