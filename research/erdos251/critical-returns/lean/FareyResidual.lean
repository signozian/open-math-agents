import FareySlope

/-!
The integer period term dominates the signed displacement. It
can vanish together with the pair correction only at positive
multiples of the Farey time in the first period.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p z : ℤ} {s q n : ℕ} {a : ℚ}

theorem quotient_controls {b l : ℤ} (e : (n:ℤ)=s*b+a.den*l)
    (h : 0 ≤ b) (q : ℕ) : l ≤ (((n+q)/a.den:ℕ):ℤ) := by
  let t := (n+q)/a.den
  have u : n+q < (t+1)*a.den :=
    (Nat.div_lt_iff_lt_mul a.den_pos).mp (Nat.lt_succ_self _)
  have k : (n:ℤ)+q < ((t:ℤ)+1)*a.den := by exact_mod_cast u
  change l ≤ (t:ℤ)
  by_contra! y
  have f := mul_le_mul_of_nonneg_left (show (t:ℤ)+1 ≤ l by omega)
    (Nat.cast_nonneg (α:=ℤ) a.den)
  linarith only [k,f,e,mul_nonneg (Nat.cast_nonneg (α:=ℤ) s) h,
    Nat.cast_nonneg (α:=ℤ) q]

theorem zero_correction {l : ℤ} {t : ℕ} (k : l ≤ (t:ℤ)) (p : 0 < q) (u : 2*q < s) :
    0 ≤ (s:ℝ)*t-2*(q:ℝ)*l ∧
      ((s:ℝ)*t-2*(q:ℝ)*l=0 → t=0 ∧ l=0) := by
  have b : (2:ℝ)*q<s := by exact_mod_cast u
  have d : (l:ℝ) ≤ t := by exact_mod_cast k
  have y : (0:ℝ) < q := by exact_mod_cast p
  have v := mul_le_mul_of_nonneg_left d y.le
  by_cases f : t=0
  · subst t
    simp only [Nat.cast_zero,mul_zero,zero_sub] at v d ⊢
    refine ⟨by linarith only [v],?_⟩
    intro h
    have e := mul_eq_zero.mp (neg_eq_zero.mp h)
    exact ⟨True.intro,by exact_mod_cast (e.resolve_left (by positivity))⟩
  have j := mul_lt_mul_of_pos_right b ((Nat.cast_pos (α:=ℝ)).mpr (Nat.pos_of_ne_zero f))
  have w : 0 < (s:ℝ)*t - 2*(q:ℝ)*l := by linarith only [v,j]
  exact ⟨w.le,fun z => (w.ne' z).elim⟩

theorem positive_case (g : Critical x r p q) (e : x=a)
    (u : FareyTime a s) (h : 1/(a.den:ℝ)<r)
    (y : 0 < n) (f : 0 ≤ (n:ℝ)*x-z) (l : (n:ℝ)*x-z < r) :
    (openCount x r n:ℝ) ≤ n*slope a s q r ∧
      ((openCount x r n:ℝ) = n*slope a s q r → s ∣ n ∧ n < a.den) := by
  obtain ⟨b,t,c,d⟩ := u.coordinates e n z
  have v : 0 ≤ b := by
    have k := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.den) f
    rw [d] at k
    exact_mod_cast k
  have w := slope_identity g e u c d y f l
  obtain ⟨r₁,r₂⟩ := zero_correction (quotient_controls c v q) g.pos (u.far e g h).2.1
  have b₁ := (Nat.cast_pos (α:=ℝ)).mpr u.1
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (w.symm ▸ r₁) b₁),?_⟩
  intro j
  rw [j,sub_self,mul_zero] at w
  obtain ⟨k,m⟩ := r₂ w.symm
  rw [m,mul_zero,add_zero] at c
  have a₁ : n+q < 1*a.den := (Nat.div_lt_iff_lt_mul a.den_pos).mp (by omega)
  exact ⟨Int.natCast_dvd_natCast.mp ⟨b,c⟩,by omega⟩

end Return251
#print axioms Return251.quotient_controls
#print axioms Return251.zero_correction
#print axioms Return251.positive_case
