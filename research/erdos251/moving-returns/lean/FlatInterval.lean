import JumpIndices

/-!
Record the cumulative change of height and error across a sequence
of zero determinants. Both factors skip the odd integers greater than one.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

def Allowed (z : ℤ) := z=1 ∨ z=2 ∨ z=4 ∨ 8≤z

namespace Trace

variable (T : Trace)

theorem factors {n m : ℕ} (a : n ≤ m)
    (f : ∀ k, n ≤ k → k < m → ¬T.jump k) :
    ∃ b c : ℤ, Allowed b ∧ Allowed c ∧ (m:ℤ) ≤ n+b/2+c/2 ∧
      T.Q n = b*T.Q m ∧ T.A m = c*T.A n ∧ T.E m = c*T.E n := by
  induction m,a using Nat.le_induction with
  | base =>
    refine ⟨1,1,Or.inl rfl,Or.inl rfl,by omega,?_,?_,?_⟩ <;> simp
  | succ i u ih =>
    obtain ⟨b,c,hb,hc,r,s,t,w⟩ := ih (fun k l g => f k l (by omega))
    unfold Allowed at hb hc
    rcases T.flat i (f i u (Nat.lt_succ_self i)) with ⟨l,g,h⟩|⟨l,g,h⟩
    · refine ⟨b,2*c,hb,by unfold Allowed;omega,by omega,
        by rw [s,l],by rw [g,t]; ring,?_⟩
      rw [h,w]
      push_cast
      ring
    · refine ⟨2*b,c,by unfold Allowed;omega,hc,by omega,
        by rw [s,l]; ring,by rw [g,t],by rw [h,w]⟩

theorem small_factors {n m : ℕ} (an : T.jump n) (am : T.jump m)
    (a : n < m) (f : ∀ k, n < k → k < m → ¬T.jump k) :
    ∃ b c : ℤ, (b=1 ∨ b=2 ∨ b=4) ∧ (c=1 ∨ c=2 ∨ c=4) ∧ (m:ℤ) ≤ (n:ℤ)+1+b/2+c/2 ∧
      T.Q (n+1) = b*T.Q m ∧ T.A m = c*T.A (n+1) ∧ T.E m = c*T.E (n+1) := by
  obtain ⟨b,c,hb,hc,r,s,t,w⟩ := T.factors (n:=n+1) (m:=m) a f
  unfold Allowed at hb hc
  have b1 : b<8 := by
    by_contra! y
    have z : 8*T.Q m ≤ T.Q (n+1) :=
      s.symm ▸ mul_le_mul_of_nonneg_right y (T.qpos m).le
    have v : T.Q (n+1) ≤ T.H m := (T.cap _).trans (T.mono a)
    have := old_large am
    have := T.qpos m
    omega
  have c1 : c<8 := by
    by_contra! y
    have l : (8:ℝ) ≤ c := by exact_mod_cast y
    have v : T.D m = c*T.D (n+1) := by
      change |T.E m| = (c:ℝ) * |T.E (n+1)|
      rw [w,abs_mul,abs_of_pos (by linarith only [l] : (0:ℝ)<c)]
    have h := T.cost (show n+1 ≤ m+5 by omega)
    rw [v,← mul_assoc,mul_right_comm] at h
    have k := new_large an
    nlinarith only [k,l,h]
  exact ⟨b,c,by omega,by omega,by omega,s,t,w⟩

end Trace

end Parity251
#print axioms Parity251.Trace.factors
#print axioms Parity251.Trace.small_factors
