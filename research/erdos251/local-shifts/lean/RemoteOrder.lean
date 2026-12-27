import PairFinal

/-!
A common endpoint with no repeated predecessor phase rules out
every shorter period on the original, unedited tail.
-/
noncomputable section
namespace LocalShift251
open Remote251

def NoReturn (a m : ℕ) : Prop :=
  ∀ b e : ℕ, b+e=a → 0 < e → e ≤ m → ∀ z : ℤ, T a-T b ≠ z

variable {a b e m j D : ℕ}

theorem later_integer {z : ℤ} (h : (2:ℝ)^b*(2^e-1)*classicalTotal=z)
    (t : ℕ) : ∃ v : ℤ, T (b+t+e)-T (b+t)=(v:ℝ) := by
  refine ⟨2^t*z+pre (b+t)-pre (b+t+e),?_⟩
  rw [T,T,← classicalTotal_eq]
  push_cast
  rw [← h,pow_add (2:ℝ) (b+t),pow_add (2:ℝ) b]
  ring

theorem NoReturn.forbid (p : NoReturn a m) (le : b+e ≤ a) (l : 0 < e)
    (u : e ≤ m) (z : ℤ) : (2:ℝ)^b*(2^e-1)*classicalTotal≠z := by
  intro h
  obtain ⟨v,g⟩ := later_integer h (a-(b+e))
  have sum : b+(a-(b+e))+e=a := by omega
  rw [sum] at g
  exact p _ e sum l u v g

theorem NoReturn.period (p : NoReturn a m) {q : ℚ}
    (eq : classicalTotal = (q:ℝ)) (fact : q.den=2^j*D)
    (l : 0 < e) (u : e ≤ m) (dv : (D:ℤ) ∣ 2^e-1) :
    a < j+e := by
  by_contra! low
  obtain ⟨v,h⟩ := dv
  apply p.forbid low l u (v*q.num)
  have w : (q.den:ℝ)*classicalTotal=q.num := by
    rw [eq,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  rw [fact] at w
  push_cast at w ⊢
  have f : (2:ℝ)^e-1=D*(v:ℝ) := by exact_mod_cast h
  rw [f,← w]
  ring

theorem billion_period (p : NoReturn a 1000000000)
    (rank : 22000000000000000+1000000000 ≤ a) {q : ℚ}
    (eq : classicalTotal = (q:ℝ)) (fact : q.den=2^j*D)
    (l : 0 < e) (dv : (D:ℤ) ∣ 2^e-1) :
    22000000000000000 < j ∨ 1000000000 < e := by
  by_cases h : e ≤ 1000000000
  · have := p.period eq fact l h dv
    omega
  · omega

end LocalShift251
#print axioms LocalShift251.later_integer
#print axioms LocalShift251.NoReturn.forbid
#print axioms LocalShift251.NoReturn.period
#print axioms LocalShift251.billion_period
