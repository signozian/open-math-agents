import ExactDisplacement

/-!
At the first omission the reference word still contains a prime
that the edited word does not use. The integer part of a proposed
shift, together with a suffix numerator, determines that prime.
-/
noncomputable section
namespace LocalShift251
open Finset Remote251 Zero251 Erase251

def Test (k b : ℕ) (X ε : ℝ) (z p : ℤ) (u : ℕ) : Prop :=
  |2*(z:ℝ)-X-2^k*((p:ℝ)+2^(b+1)*(u:ℝ))| ≤ ε

def key (k b : ℕ) (z p : ℤ) (u : ℕ) : ℤ :=
  2*z-2^k*(p+2^(b+1)*(u:ℤ))

variable {k b : ℕ} {X ε : ℝ} {z z' p p' : ℤ} {u u' : ℕ}

theorem Test.dist (t : Test k b X ε z p u) :
    |(key k b z p u:ℝ)-X| ≤ ε := by
  unfold key
  push_cast
  rwa [show 2*(z:ℝ)-2^k*((p:ℝ)+2^(b+1)*u)-X =
      2*z-X-2^k*(p+2^(b+1)*(u:ℝ)) by ring]

theorem Test.agree (t : Test k b X ε z p u) (s : Test k b X ε z' p' u') (a : 2*ε<1) :
    key k b z p u = key k b z' p' u' := by
  have h := abs_le.mp t.dist
  have g := abs_le.mp s.dist
  have j : |((key k b z p u-key k b z' p' u':ℤ):ℝ)| < 1 := by
    rw [Int.cast_sub,abs_lt]
    constructor <;> linarith
  exact sub_eq_zero.mp (Info251.cast_zero j)

theorem Test.recover (t : Test k b X ε z p u) (s : Test k b X ε z p' u) (a : 2*ε<1) :
    p=p' := by
  have h := t.agree s a
  unfold key at h
  have eq : (2:ℤ)^k*p=2^k*p' := by linarith only [h]
  exact mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0) eq

theorem Test.residue (t : Test k b X ε z p u) (s : Test k b X ε z' p' u') (a : 2*ε<1) :
    (2:ℤ)^k ∣ 2*(z-z') := by
  have h := t.agree s a
  unfold key at h
  refine ⟨p+2^(b+1)*(u:ℤ)-(p'+2^(b+1)*(u':ℤ)),?_⟩
  linarith only [h]

theorem Test.low (t : Test (k+1) b X ε z p u)
    (s : Test (k+1) b X ε z' p' u') (a : 2*ε<1) :
    (2:ℤ)^k ∣ z-z' := by
  obtain ⟨q,hq⟩ := t.residue s a
  refine ⟨q,?_⟩
  rw [pow_succ'] at hq
  linarith only [hq]

end LocalShift251
#print axioms LocalShift251.Test.agree
#print axioms LocalShift251.Test.recover
#print axioms LocalShift251.Test.residue
#print axioms LocalShift251.Test.low
