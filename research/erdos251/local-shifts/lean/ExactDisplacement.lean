import ShiftCensus

/-!
Retaining the true infinite continuation makes the meaning of the
integer comparison precise. It also explains why one exact nonempty
edit would already force a rational total.
-/
noncomputable section
namespace LocalShift251
open Finset Remote251 Zero251 Erase251 Filter

def Exact (r w u : ℕ) (A : Finset ℕ) : Prop :=
  2^r*(front A (r+w)-classicalTotal)=(u:ℝ)

variable {A : Finset ℕ} {r w u : ℕ} {W : ℕ → ℕ}

theorem shift_identity (h : A ⊆ range (r+w)) (u : ℕ) :
    (2:ℝ)^w*(2^r*(front A (r+w)-classicalTotal)-u) =
     (den r w A.card:ℝ)*classicalTotal-(offset r w u A:ℝ) := by
  have t := Limit251.normalized_word A (r+w)
  have b := card_le_card h
  rw [card_range] at b
  have n : A.card+kept A (r+w)=r+w := by rw [kept_eq _ _ h]; omega
  have v := congrArg (fun x : ℝ => 2^A.card*x) t
  rw [← mul_assoc,← pow_add,n,T,← classicalTotal_eq] at v
  rw [den_cast,offset]
  push_cast
  rw [pow_add (2:ℝ) r w] at v ⊢
  linarith only [v]

theorem exact_iff (h : A ⊆ range (r+w)) (u : ℕ) :
    Exact r w u A ↔ (den r w A.card:ℝ)*classicalTotal=(offset r w u A:ℝ) := by
  rw [← sub_eq_zero,← shift_identity h,mul_eq_zero]
  simp only [or_iff_right (by positivity : (2:ℝ)^w ≠ 0),sub_eq_zero,Exact]

theorem exact_implies_rational (h : A ⊆ range (r+w)) (p : 0 < A.card)
    (s : Exact r w u A) : ∃ q : ℚ, classicalTotal = (q:ℝ) := by
  refine ⟨(offset r w u A:ℚ)/den r w A.card,?_⟩
  have b : (den r w A.card:ℝ) ≠ 0 := by exact_mod_cast (den_pos r w p).ne'
  push_cast
  rw [eq_div_iff b,mul_comm]
  exact (exact_iff h u).mp s

theorem Regular.exact_test (g : Regular W) {q : ℚ} (eq : classicalTotal = (q:ℝ)) :
    ∀ᶠ r in atTop, ∀ A : Finset ℕ, A ⊆ range (r+W r) → A.card ≤ W r →
      ∀ u : ℕ, Accept r (W r) u A ↔ Exact r (W r) u A := by
  filter_upwards [g.grows.eventually (eventually_ge_atTop (2*q.den)), g.near,g.certify]
    with r width toNear ofExact A sub count u
  rw [Accept,cancel_common sub,exact_iff sub]
  have b : 2*q.den < 2^(7*W r) := by
    have := Nat.lt_two_pow_self (n:=7*W r)
    omega
  exact ⟨fun h => Near.rigid eq b (toNear _ count _ h),ofExact _ count _⟩

end LocalShift251
#print axioms LocalShift251.shift_identity
#print axioms LocalShift251.exact_iff
#print axioms LocalShift251.exact_implies_rational
#print axioms LocalShift251.Regular.exact_test
