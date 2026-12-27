import SteeredInterval

/-!
The envelope is the only asymptotic input in the unequal-length
criterion. It is a consequence of the prime number theorem on paper.
-/
noncomputable section
namespace Collision251
open Remote251 Zero251 Filter

theorem upper_order {n : ℕ} {q : ℚ} (eq : classicalTotal=(q:ℝ))
    (l : 4096 ≤ n) (ready : ∀ i j, CloseRanks n i j → Endpoints n i j (power n))
    (s : ThreeTest n) : n ≤ 1200*q.den := by
  obtain ⟨i,j,c,t⟩ := s
  obtain ⟨z,p,b⟩ := from_word l (ready i j c) t
  have t₁ := mul_le_mul_of_nonneg_left (grid_lower eq p) (Nat.cast_nonneg (α:=ℝ) n)
  have t₂ := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) q.den)
  have v : (n:ℝ) ≤ 1200*q.den := by linarith only [t₁,t₂]
  exact_mod_cast v

theorem interval_iff (upper : Envelope) :
    (type_of% @Erdos251.erdos_251) ↔ Cofinal ThreeTest := by
  change Irrational total ↔ _
  obtain ⟨K,g⟩ := eventually_atTop.1 upper
  constructor
  · intro h N
    obtain ⟨n,l,i,j,t,z,a,b⟩ :=
      narrow_visits (sufficient (pinned_iff.mp h)) (N+K+4096)
    exact ⟨n,by omega,i,j,t,narrow_word (by omega) (g _ (by omega) i j t) a b⟩
  · intro yes
    have ir : Irrational classicalTotal := by
      by_contra rat
      obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
      obtain ⟨n,l,h⟩ := yes (1200*q.den+K+4096)
      have := upper_order eq (by omega : 4096 ≤ n) (g n (by omega)) h
      omega
    rw [classicalTotal_eq] at ir
    exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast ir)

def Triple (n : ℕ) (D : ℤ) : Prop :=
  ∃ x y z : ℕ, Nat.Prime x ∧ Nat.Prime y ∧ Nat.Prime z ∧
    79*p n < 100*x ∧ 100*x < 81*p n ∧
    91*p n < 100*y ∧ 100*y < 93*p n ∧
    18*p n < 100*z ∧ 100*z < 70*p n ∧ D=2*(x:ℤ)+y-2*z

def TripleTest (n : ℕ) : Prop :=
  ∃ i j : ℕ, CloseRanks n i j ∧ GoodWord n i j (power n) ∧
    Triple n (residue i j (power n))

def Ternary : Prop :=
  ∀ᶠ n in atTop, ∀ i j, CloseRanks n i j → GoodWord n i j (power n) →
     Triple n (residue i j (power n))

theorem three_primes_iff (upper : Envelope) (cover : Ternary) :
    (type_of% @Erdos251.erdos_251) ↔ Cofinal TripleTest := by
  rw [interval_iff upper]
  constructor
  · intro yes N
    obtain ⟨k,h⟩ := eventually_atTop.1 cover
    obtain ⟨n,b,i,j,c,g⟩ := yes (N+k)
    exact ⟨n,by omega,i,j,c,g,h _ (by omega) _ _ c g⟩
  · intro yes N
    obtain ⟨n,b,i,j,c,g,_⟩ := yes N
    exact ⟨n,b,i,j,c,g⟩

end Collision251
#print axioms Collision251.upper_order
#print axioms Collision251.interval_iff
#print axioms Collision251.three_primes_iff
