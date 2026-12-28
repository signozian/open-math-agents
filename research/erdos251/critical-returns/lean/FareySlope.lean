import FareyShape

/-!
At a positive error the difference between the proposed rate and
the actual count has a simple form in the two integer coordinates.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def slope (a : ℚ) (s q : ℕ) (r : ℝ) := 2*r - 2*(q:ℝ)/((a.den:ℝ)*s)

variable {x r : ℝ} {p z : ℤ} {s q n : ℕ} {a : ℚ}

theorem slope_fits (e₀ : x=a) (g : Critical x r p q) (h : FareyTime a s)
    (b : 1/(a.den:ℝ)<r) : 0 < slope a s q r ∧ q*slope a s q r < 1 := by
  have v : (0:ℝ)<a.den := by exact_mod_cast a.den_pos
  have u : (0:ℝ)<q := by exact_mod_cast g.pos
  have w : (0:ℝ)<s := by exact_mod_cast h.1
  have d : 2*(q:ℝ)/((a.den:ℝ)*s) < 2*r := by
    rw [div_lt_iff₀ (by positivity)]
    have e := (div_lt_iff₀ v).mp b
    have l : (q:ℝ) < s := by
      have k := (h.far e₀ g b).2.1
      exact_mod_cast (show q<s by omega)
    nlinarith only [l,mul_lt_mul_of_pos_right e w]
  exact ⟨sub_pos.mpr d,by unfold slope;linarith only [g.narrow,
    show (0:ℝ) ≤ q*(2*(q:ℝ)/((a.den:ℝ)*s)) by positivity]⟩

theorem slope_identity (g : Critical x r p q) (e : x=a)
    (f : FareyTime a s) {b l : ℤ}
    (y : (n:ℤ)=s*b+a.den*l) (w : (a.den:ℝ)*(n*x-z)=b)
    (k : 0<n) (t : 0 ≤ (n:ℝ)*x-z) (u : (n:ℝ)*x-z<r) :
    (s:ℝ)*(n*slope a s q r-openCount x r n) =
      s*(((n+q)/a.den:ℕ):ℝ)-2*(q:ℝ)*(l:ℝ) := by
  have v := g.positive_period e k t u
  have j := congrArg (Int.cast (R:=ℝ)) y
  push_cast at j
  have a₁ : 0 < (a.den:ℝ) := by exact_mod_cast a.den_pos
  have b₁ : 0 < (s:ℝ) := by exact_mod_cast f.1
  have c : (a.den:ℝ)*s*(2*(q:ℝ)/((a.den:ℝ)*s))=2*(q:ℝ) := by field_simp
  apply mul_left_cancel₀ a₁.ne'
  unfold slope
  linear_combination (a.den:ℝ)*s*v + 2*(q:ℝ)*s*w - 2*(q:ℝ)*j - (n:ℝ)*c

end Return251
#print axioms Return251.slope_fits
#print axioms Return251.slope_identity
