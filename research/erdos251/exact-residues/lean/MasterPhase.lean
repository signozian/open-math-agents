import LiftInterval

/-!
Deleting e labels and scaling by d times a power of two leaves a
translate of a finite residue distribution. Its reference atom is
the actual unedited Horner residue.
-/
noncomputable section
namespace Peak251
open Finset Erase251 Remote251 Zero251 Info251

variable {A : Finset ℕ} {n e v l d : ℕ}

theorem early_phase (base : A ⊆ range n) (l : ℕ) :
    closed A (n+l) ≡ pre (n+l) [MOD 2^l] := by
  have h := extend_num base l
  rw [Nat.modEq_iff_dvd]
  refine ⟨(pre n:ℤ) - closed A n,?_⟩
  have z := congrArg (fun x : ℕ => (x:ℤ)) h
  push_cast at z ⊢
  linarith only [z]

theorem phase_identity (A : Finset ℕ) (u : kept A n = v+l) (d : ℕ) :
    2^l*((d:ℝ)*2^v*front A n - 2^(n-l)*(d*classicalTotal)) =
        d*((closed A n:ℝ) - pre n) := by
  have a := size_eq A n
  have e : 2^l*(2:ℝ)^(n-l) = 2^n := by
    rw [← pow_add,show l+(n-l)=n by omega]
  have t := Limit251.normalized_word A n
  rw [u,pow_add,T,← classicalTotal_eq] at t
  rw [mul_sub,← mul_assoc ((2:ℝ)^l) ((2:ℝ)^(n-l)),e]
  linear_combination (d:ℝ)*t

theorem phase_iff (u : kept A n = v+l) (od : Odd d) :
    (∃ z : ℤ, (d:ℝ)*2^v*front A n - 2^(n-l)*(d*classicalTotal) = z) ↔
       closed A n ≡ pre n [MOD 2^l] := by
  have a := phase_identity A u d
  rw [Nat.modEq_iff_dvd]
  constructor
  · rintro ⟨z,eq⟩
    rw [eq] at a
    have c : IsCoprime (2:ℤ) (d:ℤ) := by
      exact_mod_cast (Nat.coprime_two_left.mpr od).isCoprime
    have dvd : (2:ℤ)^l ∣ (closed A n:ℤ)-pre n := by
      apply c.pow_left.dvd_of_dvd_mul_left
      exact ⟨z,by exact_mod_cast a.symm⟩
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (by simpa only [neg_sub] using dvd.neg_right)
  · rintro ⟨z,eq⟩
    have h : (pre n:ℝ) - closed A n = 2^l*(z:ℝ) := by exact_mod_cast eq
    refine ⟨-(d*z),?_⟩
    push_cast
    apply mul_left_cancel₀ (by positivity : (2:ℝ)^l ≠ 0)
    rw [a]
    linear_combination -(d:ℝ)*h

theorem phase_zero (u : kept A n = v+l) (od : Odd d) (g : Grid d) :
    (∃ z : ℤ, (d:ℝ)*2^v*front A n = z) ↔ closed A n ≡ pre n [MOD 2^l] := by
  obtain ⟨b,eb⟩ := g
  rw [← phase_iff u od,eb]
  constructor
  · rintro ⟨z,eq⟩
    exact ⟨z-2^(n-l)*b,by push_cast; rw [eq]⟩
  · rintro ⟨z,eq⟩
    refine ⟨z+2^(n-l)*b,?_⟩
    push_cast
    linarith only [eq]

end Peak251
#print axioms Peak251.early_phase
#print axioms Peak251.phase_identity
#print axioms Peak251.phase_iff
#print axioms Peak251.phase_zero
