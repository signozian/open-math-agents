import PairFinal

/-!
Integer tests for small positive displacements of the full prime sum.
The first r labels are compulsory, and the final 9w are compulsory.
The integer u in the test is measured in units of 2^(-r).
-/
noncomputable section
namespace LocalShift251
open Finset Remote251 Erase251 Zero251

def last (r w : ℕ) := r+10*w

def residual (r w e : ℕ) (z : ℤ) : ℤ :=
  (2^e-1)*(pre (last r w):ℤ) - 2^(9*w)*z

def offset (r w u : ℕ) (A : Finset ℕ) : ℤ :=
  2^A.card*((pre (r+w):ℤ)-closed A (r+w)) + 2^w*(u:ℤ)

def change (r w u : ℕ) (A : Finset ℕ) : ℤ :=
  2^A.card*(closed A (last r w):ℤ) - pre (last r w) - 2^(10*w)*(u:ℤ)

def Accept (r w u : ℕ) (A : Finset ℕ) : Prop :=
  |change r w u A| ≤ 2^(2*w)

def Pulse (r w e : ℕ) : Prop := ∃ z : ℤ, |residual r w e z| ≤ 2^(2*w)

theorem cancel_common {r w : ℕ} {A : Finset ℕ} (sub : A ⊆ range (r+w)) (u : ℕ) :
    change r w u A = residual r w A.card (offset r w u A) := by
  have v := Peak251.extend_num sub (9*w)
  rw [show r+w+9*w=last r w by unfold last; omega] at v
  have g := congrArg (fun a : ℕ => (a:ℤ)) v
  push_cast at g
  have b : (closed A (last r w):ℤ) = pre (last r w) -
      2^(9*w)*((pre (r+w):ℤ)-closed A (r+w)) := by linarith only [g]
  rw [change,b,residual,offset,show 10*w=9*w+w by omega,pow_add]
  ring

theorem accepted_pulse {r w u : ℕ} {A : Finset ℕ} (sub : A ⊆ range (r+w))
    (hit : Accept r w u A) : Pulse r w A.card :=
  ⟨offset r w u A,by rwa [Accept,cancel_common sub] at hit⟩

end LocalShift251
#print axioms LocalShift251.cancel_common
#print axioms LocalShift251.accepted_pulse
