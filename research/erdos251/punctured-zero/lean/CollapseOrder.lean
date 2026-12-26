import PrimeCollapse

/-!
A block can collapse to an integer exactly when the length decrease h
satisfies a multiplicative congruence at the reduced tail denominator.
-/
noncomputable section
namespace Info251
open Remote251

def Reduced (D : ℕ) (x : ℝ) : Prop :=
  0 < D ∧ ∃ z : ℤ, (D:ℝ)*x = z ∧ IsCoprime (D:ℤ) z

variable {D i h : ℕ} {x : ℝ}

theorem Reduced.dvd_criterion (red : Reduced D x) (c : ℤ) :
    (∃ b : ℤ, (c:ℝ)*x = b) ↔ (D:ℤ) ∣ c := by
  obtain ⟨hd,z,e,co⟩ := red
  constructor
  · rintro ⟨b,f⟩
    apply co.dvd_of_dvd_mul_right
    refine ⟨b,?_⟩
    have eq : (c:ℝ)*z = D*(b:ℝ) := by rw [← e,← f]; ring
    exact_mod_cast eq
  · rintro ⟨k,hk⟩
    refine ⟨k*z,?_⟩
    rw [hk]
    push_cast
    rw [← e]
    ring

theorem collapse_integer (red : Reduced D (T (i+1))) :
    (∃ u : ℤ, collapse i h = u) ↔ (D:ℤ) ∣ 2^h-1 := by
  let c : ℤ := (p i:ℤ) + horner (offsets (i+1) 0) h
  have eq : collapse i h = (c:ℝ) - (((2:ℤ)^h-1:ℤ):ℝ)*T (i+1) := by
    rw [collapse_residue]
    unfold c
    push_cast
    rfl
  rw [← red.dvd_criterion]
  constructor
  · rintro ⟨u,e⟩
    refine ⟨c-u,?_⟩
    rw [Int.cast_sub c u]
    linarith only [e,eq]
  · rintro ⟨u,e⟩
    refine ⟨c-u,?_⟩
    rw [Int.cast_sub,eq,e]

theorem period_returns (red : Reduced D (T (i+1))) (odd : Nat.Coprime 2 D) :
    ∃ u : ℤ, collapse i D.totient = u := by
  apply (collapse_integer red).mpr
  have a := Nat.modEq_iff_dvd.mp (Nat.ModEq.pow_totient odd).symm
  simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using a

end Info251
#print axioms Info251.Reduced.dvd_criterion
#print axioms Info251.collapse_integer
#print axioms Info251.period_returns
