import SignedDefect

/-!
If the two retained lengths differ by one then an exact comparison
of the defects is a congruence modulo the larger binary power.
-/
noncomputable section
namespace Collision251
open Finset Erase251 Remote251 Zero251

variable {A B : Finset ℕ} {m n k : ℕ}

theorem same_den (p : kept A m=k+1) (q : kept B n=k) :
    (2:ℝ)^(k+1)*(defect A m-defect B n) =
      ((deficit A m-2*deficit B n:ℤ):ℝ) := by
  rw [defect,defect,p,q,pow_succ]
  push_cast
  field_simp

theorem exact_mod (p : kept A m=k+1) (q : kept B n=k) :
    Match A B m n ↔ (2:ℤ)^(k+1) ∣ deficit A m-2*deficit B n := by
  unfold Match
  constructor
  · rintro ⟨z,h⟩
    have v := same_den p q
    rw [h] at v
    refine ⟨z,?_⟩
    exact_mod_cast v.symm
  · rintro ⟨z,h⟩
    have v := same_den p q
    rw [h] at v
    push_cast at v
    exact ⟨z,mul_left_cancel₀ (by positivity : (2:ℝ)^(k+1) ≠ 0) v⟩

theorem full_mod {e f : ℕ} (p : kept A (e+(k+1))=k+1) (q : kept B (f+k)=k) :
    Match A B (e+(k+1)) (f+k) ↔
      (2:ℤ)^(k+1) ∣ word e (k+1)-2*word f k -
         (closed A (e+(k+1))-2*(closed B (f+k):ℤ)) := by
  rw [exact_mod p q,deficit,deficit,word_pre,word_pre]
  have d : (2:ℤ)^(k+1) ∣ 2^(k+1)*((pre e:ℤ)-pre f) := dvd_mul_right ..
  rw [show (2:ℤ)^(k+1)*pre e+word e (k+1)-closed A (e+(k+1))-
        2*(2^k*pre f+word f k-closed B (f+k)) =
        word e (k+1)-2*word f k-(closed A (e+(k+1))-2*(closed B (f+k):ℤ))+
        2^(k+1)*((pre e:ℤ)-pre f) by rw [pow_succ]; ring]
  exact dvd_add_left d

end Collision251
#print axioms Collision251.same_den
#print axioms Collision251.exact_mod
#print axioms Collision251.full_mod
