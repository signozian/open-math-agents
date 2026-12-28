import TestedColumns

/-!
An alternative integer representation records a signed
remainder directly. Both the prime update and a change of
basis preserve the necessary congruence.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

structure Residue where
  q : ℤ
  r : ℤ

def Residue.valid (u : Residue) (n : ℕ) :=
  (2:ℤ)^(2*n) ∣ u.q*bits n-u.r

def Residue.step (u : Residue) (n : ℕ) : Residue :=
  ⟨u.q,4*u.r+rise n*u.q⟩

def combine (u v : Residue) (a b : ℤ) : Residue :=
  ⟨a*u.q+b*v.q,a*u.r+b*v.r⟩

def area (u v : Residue) := u.q*v.r-v.q*u.r

def Residue.short (u : Residue) (n : ℕ) :=
  4*u.q.natAbs ≤ halfSpan n ∧ 4*sizeAt n*u.r.natAbs ≤ 2^n

variable {n : ℕ} {u v : Residue}

theorem Residue.advance (p : u.valid n) : (u.step n).valid (n+1) := by
  obtain ⟨k,g⟩ := p
  refine ⟨k,?_⟩
  simp only [step,bits_step]
  push_cast
  rw [show 2*(n+1)=2*n+2 by omega,pow_add]
  linear_combination 4*g

theorem combination_valid (p : u.valid n) (q : v.valid n) (a b : ℤ) :
    (combine u v a b).valid n := by
  obtain ⟨s,x⟩ := p
  obtain ⟨t,y⟩ := q
  refine ⟨a*s+b*t,?_⟩
  simp only [combine]
  linear_combination a*x+b*y

theorem area_step (u v : Residue) (n : ℕ) :
    area (u.step n) (v.step n) = 4*area u v := by
  simp only [area,Residue.step]
  ring

theorem area_change (u v : Residue) (a b c d : ℤ) :
    area (combine u v a c) (combine u v b d) = (a*d-b*c)*area u v := by
  simp only [area,combine]
  ring

theorem extract_pair (p : u.valid n) (q : v.valid n) (h : area u v ≠ 0)
    (l : u.short n) (r : v.short n) : tested n := by
  obtain ⟨s,x⟩ := p
  obtain ⟨t,y⟩ := q
  have a : remainderOf n ⟨u.q,s⟩ = u.r := by
    simp only [remainderOf];linarith only [x]
  have b : remainderOf n ⟨v.q,t⟩ = v.r := by
    simp only [remainderOf];linarith only [y]
  refine ⟨⟨u.q,s⟩,⟨v.q,t⟩,?_,⟨l.1,by rw [a];exact l.2⟩,⟨r.1,by rw [b];exact r.2⟩⟩
  change u.q*t ≠ v.q*s
  intro e
  apply h
  unfold area
  linear_combination v.q*x-u.q*y-(2:ℤ)^(2*n)*e

end Projective251
#print axioms Projective251.Residue.advance
#print axioms Projective251.combination_valid
#print axioms Projective251.area_step
#print axioms Projective251.area_change
#print axioms Projective251.extract_pair
