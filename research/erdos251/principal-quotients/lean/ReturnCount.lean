import ClosedChord
import DigitRun
import FirstMultiplier

/-!
The doubled radius is used once, on a difference of multipliers.
The initial interval can then have any length, even much larger
than the certified denominator range.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def countZero (x r : ℝ) (M : ℕ) :=
  ((Icc 1 M).filter (fun i : ℕ => inside (i*x) r)).card

def NoReturn (x r : ℝ) (B : ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → b ≤ B → ¬inside (b*x) (2*r)

variable {x r : ℝ} {M B C : ℕ}

theorem separated_zero (h : ∀ b : ℕ, 0 < b → b ≤ B → Separated C x b)
    (s : (allowance C B:ℝ)*B*(2*r) ≤ 1) : NoReturn x r B := by
  rintro b p l ⟨z,k⟩
  apply (h b p l z).not_ge
  have e : (allowance C b:ℝ)*b ≤ (allowance C B:ℝ)*B :=
    by exact_mod_cast Nat.mul_le_mul (price_mono C l) l
  exact (mul_le_mul e k (abs_nonneg _) (by positivity)).trans s

theorem NoReturn.count (h : NoReturn x r B) (p : 0 ≤ r) (M : ℕ) :
    countZero x r M*(B+1) ≤ M := by
  unfold countZero
  apply Average251.packed
  · intro i hi
    obtain ⟨e,z,k⟩ := mem_filter.mp hi
    obtain ⟨a,c⟩ := mem_Icc.mp e
    exact ⟨lt_of_not_ge (fun t => h i a t ⟨z,by linarith only [p,k]⟩),c⟩
  intro i hi j hj e
  obtain ⟨_,a,b⟩ := mem_filter.mp hi
  obtain ⟨_,c,d⟩ := mem_filter.mp hj
  apply Nat.succ_le_of_lt
  by_contra! f
  apply h (j-i) (Nat.sub_pos_of_lt e) f
  refine ⟨c-a,?_⟩
  rw [Nat.cast_sub e.le,Int.cast_sub,abs_le]
  obtain ⟨l,u⟩ := abs_le.mp b
  obtain ⟨l',u'⟩ := abs_le.mp d
  constructor <;> linarith only [l,u,l',u']

end Principal251
#print axioms Principal251.separated_zero
#print axioms Principal251.NoReturn.count
