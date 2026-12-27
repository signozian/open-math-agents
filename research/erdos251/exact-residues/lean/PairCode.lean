import PrefixTranslation

/-!
A fixed pair of omission counts. The comparison cancels a common
suffix and leaves one integer test, without a free denominator.
-/
noncomputable section
namespace Peak251
open Finset Erase251 Remote251

def stop (e : ℕ) := e^2+10*e

def factor (e : ℕ) : ℕ := 2^(4*e)*(2^e-1)

def delta (e : ℕ) (A B : Finset ℕ) : ℤ :=
  closed A (4*e) - 2^e*(closed B (4*e):ℤ) + (2^e-1)*(pre (4*e):ℤ)

def comparison (e : ℕ) (A B : Finset ℕ) : ℤ :=
  2^e*(closed B (stop e):ℤ) - closed A (stop e)

def scalar (e : ℕ) (z : ℤ) : ℤ :=
  (2^e-1)*(pre (stop e):ℤ) - 2^(e^2+6*e)*z

def Signal (e : ℕ) : Prop := ∃ z : ℤ, Even z ∧ |scalar e z| ≤ 2^(6*e)

structure Pair (e : ℕ) (A B : Finset ℕ) : Prop where
  left_bound : A ⊆ range (4*e)
  right_bound : B ⊆ range (4*e)
  left_count : A.card = 2*e
  right_count : B.card = 3*e
  left_first : 0 ∈ A
  right_first : 0 ∉ B
  right_last : 4*e-1 ∈ B

def Witness (e : ℕ) : Prop :=
  ∃ A B : Finset ℕ, Pair e A B ∧ |comparison e A B| ≤ 2^(6*e)

variable {e : ℕ} {A B : Finset ℕ}

theorem pair_code (o : Pair e A B) : comparison e A B = scalar e (delta e A B) := by
  let t := e^2+6*e
  have shift (U : Finset ℕ) (h : U ⊆ range (4*e)) :
      (closed U (stop e):ℤ) = pre (stop e) +
        2^(e^2+6*e)*((closed U (4*e):ℤ)-pre (4*e)) := by
    have z := extend_num h t
    rw [show 4*e+t = stop e by unfold stop t; omega] at z
    have w := congrArg (fun x : ℕ => (x:ℤ)) z
    push_cast at w
    unfold t at w
    linarith only [w]
  rw [comparison,shift B o.right_bound,shift A o.left_bound,scalar,delta]
  ring

theorem even_delta (pos : 0 < e) (o : Pair e A B) : Even (delta e A B) := by
  have l : 2 ≤ kept A (4*e) := by rw [kept_eq _ _ o.left_bound,o.left_count]; omega
  obtain ⟨a,h⟩ := kept_odd l
  obtain ⟨b,g⟩ := unedited_odd (by omega : 2 ≤ 4*e)
  obtain ⟨t,hp⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [delta,h,g]
  push_cast
  rw [show (2:ℤ)^e = 2*2^t by rw [hp,pow_succ']]
  refine ⟨(a:ℤ)-b+2^t*(2*b+1-(closed B (4*e):ℤ)),?_⟩
  ring

theorem witness_signal (pos : 0 < e) (h : Witness e) : Signal e := by
  obtain ⟨A,B,o,good⟩ := h
  exact ⟨_,even_delta pos o,by rwa [pair_code o] at good⟩

end Peak251
#print axioms Peak251.pair_code
#print axioms Peak251.even_delta
#print axioms Peak251.witness_signal
