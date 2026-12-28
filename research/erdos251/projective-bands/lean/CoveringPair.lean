import FrozenStrip

/-!
Two independent integer columns give a covering rectangle at
any real center and any horizontal translate. Rounding to even
coefficients permits any prescribed parity of the multiplier.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

structure Column where
  q : ℤ
  z : ℤ

def Column.gap (c : Column) (x : ℝ) := c.q*x - c.z

def independent (c d : Column) := c.q*d.z ≠ d.q*c.z

variable {c d : Column} {x y : ℝ}

theorem independent.ne (p : independent c d) (x : ℝ) :
    (c.q:ℝ)*d.gap x - (d.q:ℝ)*c.gap x ≠ 0 := by
  have e : (c.q:ℝ)*d.z ≠ (d.q:ℝ)*c.z := by exact_mod_cast (show c.q*d.z ≠ d.q*c.z from p)
  unfold Column.gap
  intro h
  exact e (by linarith only [h])

theorem coefficients (p : independent c d) (x u v : ℝ) :
    ∃ a b : ℝ, a*c.q+b*d.q=u ∧ a*c.gap x+b*d.gap x=v := by
  have e := p.ne x
  let T := (c.q:ℝ)*d.gap x - (d.q:ℝ)*c.gap x
  refine ⟨(u*d.gap x-d.q*v)/T,(c.q*v-u*c.gap x)/T,?_⟩
  unfold T
  constructor <;> rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff e] <;> ring

theorem even_round (x : ℝ) : ∃ j : ℤ, |2*(j:ℝ)-x| ≤ 1 := by
  refine ⟨round (x/2),?_⟩
  have b := abs_le.mp (abs_sub_round (x/2))
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2]

theorem rounded_linear {u v a b r t : ℝ}
    (p : |r-a| ≤ 1) (q : |t-b| ≤ 1) :
    |r*u+t*v-(a*u+b*v)| ≤ |u|+|v| := by
  rw [show r*u+t*v-(a*u+b*v)=(r-a)*u+(t-b)*v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) p)
    (mul_le_of_le_one_left (abs_nonneg _) q)

theorem parity_cover (p : independent c d) (x u v : ℝ) (k : ℤ) :
    ∃ m z : ℤ, 2 ∣ m-k ∧ |(m:ℝ)-u| ≤ |(c.q:ℝ)| + |(d.q:ℝ)| ∧
      |(m:ℝ)*x-z-v| ≤ |c.gap x| + |d.gap x| := by
  obtain ⟨a,b,h,j⟩ := coefficients p x (u-k) (v-k*x)
  obtain ⟨r,s⟩ := even_round a
  obtain ⟨t,w⟩ := even_round b
  refine ⟨k+2*(r*c.q+t*d.q),2*(r*c.z+t*d.z),⟨r*c.q+t*d.q,by ring⟩,?_,?_⟩
  · have z := rounded_linear (u:=(c.q:ℝ)) (v:=(d.q:ℝ)) s w
    rw [h] at z
    push_cast
    convert z using 2
    ring
  · have z := rounded_linear (u:=c.gap x) (v:=d.gap x) s w
    rw [j] at z
    push_cast
    unfold Column.gap at z ⊢
    convert z using 2
    ring

end Projective251
#print axioms Projective251.independent.ne
#print axioms Projective251.coefficients
#print axioms Projective251.even_round
#print axioms Projective251.rounded_linear
#print axioms Projective251.parity_cover
