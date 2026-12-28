import TwoArguments
import PairArc

/-!
A large initial sum of partial quotients forces a large positive
excess on a closed arc at some length below the next denominator.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def Excess (D : ℕ) (x : ℝ) (M : ℕ) : Prop :=
  ∃ t r : ℝ, 0 ≤ r ∧ r ≤ 1/2 ∧
    (allowance D M:ℝ) < (tally x t r M:ℝ)-2*r*M

variable {C D a w i k d : ℕ} {V : Basis} {x : ℝ}

theorem Run.large_arc (s : Run C D (startBasis a) V 0 w i)
    (g : Straddle x V.1 V.2) :
    ∃ M : ℕ, 0 < M ∧ M ≤ V.2.2 ∧
      ∃ t r : ℝ, 0 ≤ r ∧ r ≤ 1/2 ∧
        (w:ℝ)-3*i ≤ 4*((tally x t r M:ℝ)-2*r*M) := by
  obtain ⟨h,l,p,c⟩ := s.two_arguments g
  obtain ⟨t,r,u,v,e⟩ := chosen_arc x (phase x l) (phase x h) (h+l+1)
  have f : pulse x (phase x h) (h+l+1) = pulse x 0 l - pulse x 0 h := by
    rw [add_comm h l,phase_pulse]
  rw [f,phase_pulse] at e
  exact ⟨h+l+1,by omega,p,t,r,u,v,by linarith only [c,e]⟩

theorem Run.excess (s : Run C D (startBasis a) V 0 w i)
    (g : Straddle x V.1 V.2) (e : V.2.2 < 2^k) (h : 4*(d*k)+3*i < w) :
    ∃ M : ℕ, 0 < M ∧ M < 2^k ∧ Excess d x M := by
  obtain ⟨M,p,l,t,r,c,y,f⟩ := s.large_arc g
  have j := l.trans_lt e
  have a := (Nat.log2_lt p.ne').mpr j
  have u : allowance d M ≤ d*k := Nat.mul_le_mul_left d a
  have b : (4:ℝ)*allowance d M+3*i < w :=
    by exact_mod_cast lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 4 u) (3*i)) h
  exact ⟨M,p,j,t,r,c,y,by linarith only [f,b]⟩

theorem Excess.fails {M : ℕ} (p : Excess d x M) : ¬Accurate d x M := by
  obtain ⟨t,r,a,b,f⟩ := p
  intro h
  exact f.not_ge (le_trans (le_abs_self _) (h t r a b).le)

end Principal251
#print axioms Principal251.Run.large_arc
#print axioms Principal251.Run.excess
#print axioms Principal251.Excess.fails
