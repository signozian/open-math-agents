import UniformBands

/-!
The integer coefficient is fixed by the rank scale and the prime
modulus. No denominator of the unknown real input has to be supplied.
-/
noncomputable section
namespace Carry251

def factor (Q : ℕ) :=
  (Nat.findGreatest (fun k => k.factorial ≤ Q.log2+1) (Q.log2+1)).factorial

def quotient (p : ℕ) := (2^(p-1)-1)/p

def coeff (Q p j : ℕ) := j*factor Q*quotient p

structure Admissible (Q p j : ℕ) : Prop where
  big : 4 ≤ Q
  prime : p.Prime
  lo : Q < p
  hi : p ≤ 2*Q
  pos : 0 < j
  bound : j ≤ Q

variable {Q p j d : ℕ}

theorem factor_bounds (h : 0 < Q) : 0 < factor Q ∧ factor Q ≤ Q := by
  have t : Q.log2+1 ≤ Q := (Nat.log2_lt h.ne').mpr (Nat.lt_two_pow_self (n:=Q))
  unfold factor
  refine ⟨Nat.factorial_pos _,le_trans ?_ t⟩
  exact Nat.findGreatest_spec (P:=fun k => k.factorial ≤ Q.log2+1) (n:=Q.log2+1)
    (m:=0) (by omega) (by change 1 ≤ Q.log2+1; omega)

theorem divides_factor (g : 0 < d) (l : 2^(d.factorial) ≤ Q) : d ∣ factor Q := by
  have t : 0 < Q := lt_of_lt_of_le (by positivity) l
  have y : d.factorial ≤ Q.log2 := (Nat.le_log2 t.ne').mpr l
  have z : d ≤ d.factorial := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial g le_rfl)
  apply Nat.dvd_factorial g
  exact Nat.le_findGreatest (by omega : d ≤ Q.log2+1) (by omega)

theorem Admissible.fermat (a : Admissible Q p j) :
    quotient p*p=2^(p-1)-1 := by
  have h : 2 < p := by have := a.big; have := a.lo; omega
  have c : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (a.prime.odd_of_ne_two h.ne')
  have t : 1 ≤ 2^(p-1) := Nat.one_le_pow _ _ (by decide)
  exact Nat.div_mul_cancel ((Nat.modEq_iff_dvd' t).mp
    (Nat.ModEq.pow_card_sub_one_eq_one a.prime c).symm)

theorem Admissible.coeff_bounds (a : Admissible Q p j) :
    0 < coeff Q p j ∧ coeff Q p j*p ≤ Q^2*2^(p-1) := by
  have q := a.big
  have l := a.lo
  have f := factor_bounds (by omega : 0 < Q)
  have g := a.fermat
  have v : 2 ≤ 2^(p-1) := by
    exact le_trans (show 2 ≤ 2^1 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have u : 0 < quotient p := by
    by_contra! b
    rw [show quotient p=0 by omega,zero_mul] at g
    omega
  unfold coeff
  refine ⟨Nat.mul_pos (Nat.mul_pos a.pos f.1) u,?_⟩
  rw [mul_assoc,g,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul a.bound f.2) (Nat.sub_le _ _)

theorem square_le {n : ℕ} (v : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, v using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem Admissible.coeff_small (a : Admissible Q p j) : coeff Q p j ≤ 2^(3*Q) := by
  refine le_trans (Nat.le_mul_of_pos_right _ a.prime.pos)
    (le_trans a.coeff_bounds.2 ?_)
  apply le_trans (Nat.mul_le_mul_right _ (square_le a.big))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := a.hi; omega)

end Carry251
#print axioms Carry251.factor_bounds
#print axioms Carry251.divides_factor
#print axioms Carry251.Admissible.fermat
#print axioms Carry251.Admissible.coeff_bounds
#print axioms Carry251.square_le
#print axioms Carry251.Admissible.coeff_small
