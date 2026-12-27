import PeriodicTest

/-!
At a candidate signal K the longer compressed word must meet one odd
residue one bit deeper than the difference of the omission counts.
That bit is the parity of the shorter numerator.
-/
noncomputable section
namespace Peak251
open Remote251 Erase251 Finset

def wanted (e : ℕ) (K : ℤ) := 2^e - (2^e-1)*(pre (4*e):ℤ) + K

def compatible (e : ℕ) (P K : ℤ) : Prop :=
  (2:ℤ)^(e+1) ∣ P-wanted e K

def solves (e : ℕ) (P K Q : ℤ) : Prop :=
  2^e*Q = P+(2^e-1)*(pre (4*e):ℤ)-K

theorem wanted_odd {e : ℕ} (p : 0 < e) {K : ℤ} (h : Even K) :
    Odd (wanted e K) := by
  obtain ⟨a,ha⟩ := unedited_odd (by omega : 2 ≤ 4*e)
  obtain ⟨b,rfl⟩ := h
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [wanted,ha,show (2:ℤ)^e = 2*2^t by rw [ht,pow_succ']]
  push_cast
  refine ⟨b+(a:ℤ)-2^(t+1)*a,?_⟩
  rw [pow_succ]
  ring

theorem parity_lift (e : ℕ) (P K : ℤ) :
    compatible e P K ↔ ∃ Q : ℤ, Odd Q ∧ solves e P K Q := by
  unfold compatible wanted solves
  rw [pow_succ]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨2*a+1,⟨a,rfl⟩,by linarith only [h]⟩
  · rintro ⟨Q,⟨a,rfl⟩,h⟩
    exact ⟨a,by linarith only [h]⟩

theorem Pair.residue {A B : Finset ℕ} {e : ℕ} (o : Pair e A B) (p : 2 ≤ e) :
    compatible e (closed A (4*e)) (delta e A B) := by
  have l : 2 ≤ kept B (4*e) := by rw [kept_eq _ _ o.right_bound,o.right_count]; omega
  refine (parity_lift ..).mpr ⟨closed B (4*e),?_,?_⟩
  · obtain ⟨a,ha⟩ := kept_odd l
    exact ⟨a,by exact_mod_cast ha⟩
  · unfold solves delta
    ring

end Peak251
#print axioms Peak251.wanted_odd
#print axioms Peak251.parity_lift
#print axioms Peak251.Pair.residue
