import Mathlib.Tactic

/-!
Exact size of the remaining freedom in a finite segment of the
doubling recurrence. Scale each half-gap by a fixed denominator d.
The starting residue can encode the phase and additional past bits.
-/
namespace Joint251

def liftPath (d : ℤ) (g : ℕ → ℤ) (a : ℤ) : ℕ → ℤ
  | 0 => a
  | n+1 => 2 * liftPath d g a n - d * g n

theorem translate (d : ℤ) (g : ℕ → ℤ) (a b : ℤ) (n : ℕ) :
    liftPath d g (a+b) n = liftPath d g a n + 2^n * b := by
  induction n with
  | zero => simp [liftPath]
  | succ n ih =>
    rw [liftPath,liftPath,ih,pow_succ]
    ring

theorem endpoint (d : ℤ) (g : ℕ → ℤ) (a M A : ℤ) (m : ℕ) (hm : 0 < M) :
    ∃ a' : ℤ, a' ≡ a [ZMOD M] ∧
      liftPath d g a' m = A + (liftPath d g a m - A) % (M * 2^m) ∧
      A ≤ liftPath d g a' m ∧ liftPath d g a' m < A + M * 2^m := by
  let B := M * 2^m
  let u := liftPath d g a m - A
  have bp : 0 < B := by unfold B; positivity
  have eq : liftPath d g (a+M*(-(u/B))) m = A + u % B := by
    rw [translate]
    have e : 2^m * (M*(-(u/B))) = -(B * (u/B)) := by unfold B; ring
    rw [e]
    have eu := Int.emod_add_mul_ediv u B
    have defu : liftPath d g a m - A = u := rfl
    omega
  refine ⟨a+M*(-(u/B)),Int.modEq_iff_dvd.mpr ?_,eq,?_,?_⟩
  · exact ⟨u/B,by ring⟩
  · rw [eq]
    exact le_add_of_nonneg_right (Int.emod_nonneg _ bp.ne')
  · rw [eq]
    exact add_lt_add_right (Int.emod_lt_of_pos u bp) A

theorem endpoint_spacing (d : ℤ) (g : ℕ → ℤ) (a b M : ℤ) (n : ℕ)
    (ab : a ≡ b [ZMOD M]) :
    liftPath d g a n ≡ liftPath d g b n [ZMOD M*2^n] := by
  obtain ⟨k,h⟩ := Int.modEq_iff_dvd.mp ab
  rw [show b = a+M*k by omega,translate,Int.modEq_iff_dvd]
  exact ⟨k,by ring⟩

theorem endpoint_test (d : ℤ) (g : ℕ → ℤ) (a M A B : ℤ) (m : ℕ) (hm : 0 < M) :
    (∃ b : ℤ, b ≡ a [ZMOD M] ∧ A ≤ liftPath d g b m ∧ liftPath d g b m < B) ↔
    A + (liftPath d g a m - A) % (M * 2^m) < B := by
  constructor
  · rintro ⟨b,ab,lo,hi⟩
    have eq : (liftPath d g a m - A) % (M*2^m) = (liftPath d g b m - A) % (M*2^m) :=
      (endpoint_spacing d g a b M m ab.symm).sub_right A
    rw [eq]
    have pos : 0 ≤ M*2^m := by positivity
    have le := mul_nonneg pos (Int.ediv_nonneg (sub_nonneg.mpr lo) pos)
    have eq' := Int.emod_add_mul_ediv (liftPath d g b m - A) (M*2^m)
    omega
  · intro ok
    obtain ⟨b,hb,eq,lo,_⟩ := endpoint d g a M A m hm
    exact ⟨b,hb,lo,by rw [eq]; exact ok⟩

theorem simultaneous (d : ℤ) (g : ℕ → ℤ) (a M A B : ℤ) (m : ℕ) (hm : 0 < M)
    (low : d ≤ A) (high : A+M*2^m ≤ B)
    (bounds : ∀ i < m, d ≤ d * g i ∧ d * g i < B) :
    ∃ b : ℤ, b ≡ a [ZMOD M] ∧ A ≤ liftPath d g b m ∧
      liftPath d g b m < A + M*2^m ∧ ∀ i ≤ m, d ≤ liftPath d g b i ∧ liftPath d g b i < B := by
  obtain ⟨b,hb,_,lo,hi⟩ := endpoint d g a M A m hm
  refine ⟨b,hb,lo,hi,?_⟩
  intro i hi'
  induction hi' using Nat.decreasingInduction with
  | self => exact ⟨low.trans lo,hi.trans_le high⟩
  | of_succ i him ih =>
    rw [liftPath] at ih
    obtain ⟨u,v⟩ := bounds i him
    omega

end Joint251
#print axioms Joint251.endpoint_test
#print axioms Joint251.simultaneous
