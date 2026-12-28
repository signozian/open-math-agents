import PackedQuotients
import DigitRun

/-!
The same binary tree can certify the accumulated cost. Each leaf
is either a positive partial quotient or a cell left empty.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def charge (a : ℕ) : ℕ × ℕ := if a = 0 then (0,0) else (a+1,1)

def meter : ℕ → ℕ → ℕ × ℕ
  | 0,w => charge w
  | n+1,w => meter n (w%2^(20*2^n)) + meter n (w/2^(20*2^n))

def Responsible (T : Panel) (B : ℕ × ℕ) : Prop :=
  ∀ (C D z : ℕ) (U : Basis), T.peak+2 ≤ allowance C U.2.2 →
    z+B.1+17 ≤ allowance (4*D) U.2.2 →
    Run C D U (act U T.product) z (z+B.1) B.2

theorem charge_one (a : ℕ) : Responsible (singletonPanel a) (charge a) := by
  intro C D z U p q
  by_cases l : a=0
  · simp only [singletonPanel,l,charge,if_true,act_initial,Nat.add_zero]
    exact Run.nil _ _
  simp only [singletonPanel,charge,if_neg l] at p q ⊢
  have k : act U ((0,1),(1,a)) = (U.2,advance U.1 U.2 a) := by
    simp [act,advance,mul_comm a]
  rw [k]
  exact Run.digit (Nat.pos_of_ne_zero l) p q

theorem decode_growth (n w : ℕ) (U : Basis) :
    U.2.2 ≤ (act U (decode n w).product).2.2 := by
  induction n generalizing U w with
  | zero =>
    by_cases p : w=0
    · simp [decode,singletonPanel,p,act_initial]
    simp only [decode,singletonPanel,if_neg p,act]
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero p)) (Nat.le_add_left _ _)
  | succ n ih =>
    rw [decode,Panel.combine,act_assoc]
    exact (ih _ U).trans (ih _ _)

theorem costs_sound (n w : ℕ) : Responsible (decode n w) (meter n w) := by
  induction n generalizing w with
  | zero => exact charge_one w
  | succ n ih =>
    intro C D z U h k
    let s := w%2^(20*2^n)
    let t := w/2^(20*2^n)
    simp only [decode,meter,Panel.combine,Prod.fst_add,Prod.snd_add,act_assoc] at h k ⊢
    have l := ih s C D z U (by dsimp [s];omega) (by dsimp [s];omega)
    have x := price_mono C (decode_growth n s U)
    have y := price_mono (4*D) (decode_growth n s U)
    have r := ih t C D (z+(meter n s).1) (act U (decode n s).product)
      (by dsimp [s,t] at *;omega) (by dsimp [s,t] at *;omega)
    rw [← add_assoc]
    exact l.join r

end Principal251
#print axioms Principal251.charge_one
#print axioms Principal251.decode_growth
#print axioms Principal251.costs_sound
