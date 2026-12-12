import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
Turning a congruent consecutive prime run and a void into two positions
with different continuations. The open R2.H1 asks for a stronger length.
Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/reductions/Erdos251.erdos_251.R2.lean
-/
noncomputable section
namespace Runs251

def p := Nat.nth Nat.Prime
def g (n : ℕ) := p (n+1)-p n

theorem inc : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

def Run (u m r M : ℕ) : Prop :=
  2*r ≤ m ∧ 0 < M ∧ p (u+m) ≤ p u + M ∧
  p (u+m)+4*M ≤ p (u+m+1) ∧
  (∀ a ≤ m, p (u+a) ≡ p u [MOD 2^r])

def Match (i j r t M : ℕ) : Prop :=
  0 < M ∧ max i j + 2*r + 2 ≤ 2^t ∧
  (∀ k < r, (2:ℤ)^(k+1) ∣ (g (i+k):ℤ)-(g (j+k):ℤ)) ∧
  (∀ k < r, g (i+r+k) ≤ M) ∧ 4*M ≤ g (j+r)

theorem run_to_match (u m r t M : ℕ) (run : Run u m r M)
    (room : u+m+r+2 ≤ 2^t) :
    ∃ i j : ℕ, j = i+r ∧ i+2*r = u+m ∧ Match i j r t M := by
  obtain ⟨len,mp,span,void,cong⟩ := run
  let i := u+m-2*r
  let j := i+r
  have eq : i+2*r = u+m := by unfold i; omega
  have inside (n : ℕ) (lo : u ≤ n) (hi : n < u+m) : 2^r ∣ g n ∧ g n ≤ M := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
    have div : 2^r ∣ g (u+a) := by
      have h := (cong a (by omega)).trans (cong (a+1) (by omega)).symm
      rw [g,Nat.add_assoc]
      exact h.dvd'
    have low := inc.monotone (show u ≤ u+a by omega)
    have high := inc.monotone (show u+a+1 ≤ u+m by omega)
    exact ⟨div,by unfold g; omega⟩
  have low : u ≤ i := by omega
  refine ⟨i,j,rfl,eq,mp,by unfold j; omega,?_,?_,?_⟩
  · intro k hk
    have div : (2:ℕ)^(k+1) ∣ 2^r := pow_dvd_pow _ (by omega)
    have first := div.trans (inside (i+k) (by omega) (by omega)).1
    have second := div.trans (inside (j+k) (by unfold j; omega) (by unfold j; omega)).1
    exact dvd_sub (by exact_mod_cast first) (by exact_mod_cast second)
  · intro k hk
    exact (inside (i+r+k) (by omega) (by omega)).2
  · rw [g,show j+r=u+m by unfold j; omega]
    omega

/-- All the same gap and index comparisons with a weaker exponent. -/
def Scale13 : Prop := ∀ A : ℕ, ∃ i j r t M : ℕ,
  let gap (n : ℕ) := Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n
  0 < M ∧ max i j + 2*r + 2 ≤ 2^t ∧ A*(t+1) < (2^r)^13 ∧
  (∀ k < r, (2 : ℤ)^(k+1) ∣ (gap (i+k) : ℤ) - (gap (j+k) : ℤ)) ∧
  (∀ k < r, gap (i+r+k) ≤ M) ∧ 4*M ≤ gap (j+r)

theorem scale13_of_runs (runs : ∀ A : ℕ, ∃ u m r t M : ℕ, Run u m r M ∧
    u+m+r+2 ≤ 2^t ∧ A*(t+1)<(2^r)^13) : Scale13 := by
  intro A
  obtain ⟨u,m,r,t,M,run,room,rate⟩ := runs A
  obtain ⟨i,j,_,_,pm,index,agree,small,big⟩ := run_to_match u m r t M run room
  exact ⟨i,j,r,t,M,pm,index,rate,agree,small,big⟩

#print axioms Runs251.run_to_match
#print axioms Runs251.scale13_of_runs
end Runs251
