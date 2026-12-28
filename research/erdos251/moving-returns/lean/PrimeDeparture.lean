import MovingEscape

/-!
The pinned step uses twice the usual prime series. At rank n the
error modulo one is exactly the prime-gap tail at rank n+1.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Remote251

def Separated (x : ℝ) (M B : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ M → ∀ a : ℤ,
    22 ≤ 49*(B:ℝ)*|(q:ℝ)*x-a|

theorem same_integer (x : ℝ) (M B : ℕ) (z : ℤ) :
    Separated x M B ↔ Separated (x-z) M B := by
  constructor
  · intro h q a b l
    have v := h q a b (l+q*z)
    push_cast at v
    rwa [show (q:ℝ)*(x-z)-l=q*x-((l:ℝ)+q*z) by ring]
  · intro h q a b l
    have v := h q a b (l-q*z)
    push_cast at v
    rwa [show (q:ℝ)*x-l=q*(x-z)-((l:ℝ)-q*z) by ring]

theorem gap_phase (n : ℕ) :
    G (n+1)=2^n*total-((pre (n+1):ℤ)+p (n+1):ℤ) := by
  rw [G,T,pow_succ]
  push_cast
  ring

theorem gap_iff (H : ℕ → ℕ) (n : ℕ) :
    Avoid total H n ↔ Separated (G (n+1)) (H n) (H (n+5)) := by
  rw [gap_phase]
  exact same_integer _ _ _ _

theorem pinned_escape {H : ℕ → ℕ} (h : Monotone H) (g : Grows H) :
    (type_of% @Erdos251.erdos_251) ↔
      ∀ m : ℕ, ∃ n, m ≤ n ∧ Separated (G (n+1)) (H n) (H (n+5)) := by
  simp_rw [← gap_iff H]
  exact moving_iff total h g

end Parity251
#print axioms Parity251.same_integer
#print axioms Parity251.gap_phase
#print axioms Parity251.gap_iff
#print axioms Parity251.pinned_escape
