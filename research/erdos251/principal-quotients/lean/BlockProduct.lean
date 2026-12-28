import OneQuotient

/-!
Products of digit matrices keep the largest quotient in the block.
The test uses its starting denominator alone to pay for each digit.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def act (U M : Basis) : Basis :=
  ((U.1.1*M.1.1+U.2.1*M.1.2,U.1.2*M.1.1+U.2.2*M.1.2),
   (U.1.1*M.2.1+U.2.1*M.2.2,U.1.2*M.2.1+U.2.2*M.2.2))

def initial : Basis := ((1,0),(0,1))

theorem act_initial (U : Basis) : act U initial = U := by simp [act,initial]

theorem act_assoc (U M N : Basis) : act U (act M N) = act (act U M) N := by
  simp only [act,Prod.mk.injEq]
  constructor <;> constructor <;> ring

structure Panel where
  product : Basis
  peak : ℕ

def Panel.sound (T : Panel) : Prop := ∀ (C : ℕ) (U : Basis),
  T.peak+2 ≤ allowance C U.2.2 → Covers C U (act U T.product)

def Panel.combine (T R : Panel) : Panel :=
  ⟨act T.product R.product, max T.peak R.peak⟩

def singletonPanel (a : ℕ) : Panel :=
  if a = 0 then ⟨initial,0⟩ else ⟨((0,1),(1,a)),a⟩

theorem singleton_sound (a : ℕ) : (singletonPanel a).sound := by
  intro C U h
  by_cases l : a=0
  · simp only [singletonPanel,l,if_true,act_initial]
    exact Covers.refl C U
  simp only [singletonPanel,if_neg l] at h ⊢
  have k : act U ((0,1),(1,a)) = (U.2,advance U.1 U.2 a) := by
    simp [act,advance,mul_comm a]
  rw [k]
  exact digit_covers (Nat.pos_of_ne_zero l) h

theorem Panel.sound.combine {T R : Panel} (l : T.sound) (r : R.sound) :
    (T.combine R).sound := by
  intro C U h
  simp only [Panel.combine,act_assoc] at h ⊢
  have u := l C U (by omega)
  intro good
  have k := price_mono C (u good).2.1
  have v := r C (act U T.product) (by omega)
  exact u.trans v good

end Principal251
#print axioms Principal251.act_initial
#print axioms Principal251.act_assoc
#print axioms Principal251.singleton_sound
#print axioms Principal251.Panel.sound.combine
