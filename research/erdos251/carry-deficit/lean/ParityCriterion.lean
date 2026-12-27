import BitTransfer

/-!
The finite search uses only primes, prime gaps and operations on
nonnegative integers. One successful choice on unbounded scales
is equivalent to simultaneous success at every prime modulus and
all multipliers on arbitrarily late dyadic scales.
-/
noncomputable section
namespace Carry251
open Remote251 Zero251

def Row (Q p j : ℕ) : Prop :=
  ∃ i : ℕ, Q ≤ i ∧ i ≤ 16*Q ∧ Odd (bitAt Q p j i)

def AnyRow (Q : ℕ) : Prop := ∃ p j : ℕ, Admissible Q p j ∧ Row Q p j

def FullRow (Q : ℕ) : Prop := ∀ p j : ℕ, Admissible Q p j → Row Q p j

theorem any_of_full {Q : ℕ} (q : 4 ≤ Q) (a : FullRow Q) : AnyRow Q := by
  obtain ⟨p,g,l,u⟩ := Nat.bertrand Q (by omega)
  have c : Admissible Q p 1 := ⟨q,g,l,u,by decide,by omega⟩
  exact ⟨p,1,c,a _ _ c⟩

theorem all_moduli (h : Irrational classicalTotal) (N : ℕ) :
    ∃ t ≥ N, FullRow (2^t) := by
  obtain ⟨t,l,g⟩ := good_scales h (N+1000000)
  have v : 1000000 ≤ 2^t := by have := Nat.lt_two_pow_self (n:=t); omega
  refine ⟨t,by omega,?_⟩
  intro p j a
  exact a.detect v (g _ a.coeff_bounds.1 a.coeff_small)

theorem row_absent {q : ℚ} (eq : classicalTotal=(q:ℝ)) {Q : ℕ}
    (n : 1000000 ≤ Q) (s : 2^q.den.factorial ≤ Q) : ¬ AnyRow Q := by
  rintro ⟨p,j,a,i,_,l,o⟩
  have t : q.den ∣ coeff Q p j :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (divides_factor q.den_pos s) _) _
  obtain ⟨m,k⟩ := t
  have v : (coeff Q p j:ℝ)*classicalTotal=((m*q.num:ℤ):ℝ) := by
    rw [k,eq,Rat.cast_def]
    push_cast
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  exact a.reference n l v o

theorem single_iff :
    (type_of% @Erdos251.erdos_251) ↔ Collision251.Cofinal AnyRow := by
  change Irrational total ↔ _
  constructor
  · intro h N
    obtain ⟨t,l,v⟩ := all_moduli (sufficient (pinned_iff.mp h)) (N+4)
    have := Nat.lt_two_pow_self (n:=t)
    exact ⟨2^t,by omega,any_of_full (by omega) v⟩
  · intro g
    apply pinned_iff.mpr
    apply necessary
    by_contra bad
    obtain ⟨q,eq⟩ := exists_rat_of_not_irrational bad
    obtain ⟨Q,n,r⟩ := g (2^q.den.factorial+1000000)
    exact row_absent eq ((Nat.le_add_left 1000000 _).trans n)
      ((Nat.le_add_right _ 1000000).trans n) r

theorem full_iff :
    (type_of% @Erdos251.erdos_251) ↔ Collision251.Cofinal (fun t => FullRow (2^t)) := by
  change Irrational total ↔ _
  constructor
  · intro h
    exact all_moduli (sufficient (pinned_iff.mp h))
  · intro g
    apply single_iff.mpr
    intro N
    obtain ⟨t,l,v⟩ := g (N+4)
    have := Nat.lt_two_pow_self (n:=t)
    exact ⟨2^t,by omega,any_of_full (by omega) v⟩

end Carry251
#print axioms Carry251.any_of_full
#print axioms Carry251.all_moduli
#print axioms Carry251.row_absent
#print axioms Carry251.single_iff
#print axioms Carry251.full_iff
