import Remote

/-!
Reduced approximations on the orbit of doubling. Reduction can only
decrease the height and the absolute error of an integer pair.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

structure Point where
  a : ℤ
  q : ℤ
  pos : 0 < q
  red : IsCoprime a q

def Point.signed (p : Point) (y : ℝ) := (p.q:ℝ)*y-p.a

def Point.err (p : Point) (y : ℝ) := |p.signed y|

def Point.det (p r : Point) := p.q*r.a - 2*r.q*p.a

theorem Point.real_pos (p : Point) : (0:ℝ) < p.q := by exact_mod_cast p.pos

theorem Point.reduce (a : ℤ) {q : ℤ} (h : 0 < q) (y : ℝ) :
    ∃ p : Point, p.q ≤ q ∧ p.err y ≤ |(q:ℝ)*y-a| := by
  let v := Rat.divInt a q
  let p : Point := ⟨v.num,v.den,by exact_mod_cast v.den_pos,v.isCoprime_num_den⟩
  have e : p.q ≤ q := Int.le_of_dvd h (Rat.den_dvd a q)
  refine ⟨p,e,?_⟩
  have q0 : (0:ℝ) < q := by exact_mod_cast h
  have eq : (p.a:ℝ)/p.q=(a:ℝ)/q := by
    change (v.num:ℝ)/(v.den:ℤ) = _
    rw [Int.cast_natCast,← Rat.cast_def]
    exact Rat.cast_divInt a q
  rw [div_eq_div_iff p.real_pos.ne' q0.ne'] at eq
  apply le_of_mul_le_mul_left _ q0
  have f : (q:ℝ)*p.signed y=p.q*((q:ℝ)*y-a) := by
    unfold Point.signed
    linarith only [eq]
  unfold Point.err
  rw [← abs_of_pos q0,← abs_mul,f,abs_mul,abs_of_pos p.real_pos,abs_of_pos q0]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (abs_nonneg _)

theorem Point.exact {p : Point} {y : ℝ} (h : p.err y=0) : ¬Irrational y := by
  have e : (p.q:ℝ)*y=p.a := sub_eq_zero.mp (abs_eq_zero.mp h)
  have s : y=(Rat.divInt p.a p.q : ℝ) := by
    rw [Rat.cast_divInt,eq_div_iff p.real_pos.ne',mul_comm]
    exact e
  exact fun f => f ⟨_,s.symm⟩

theorem Point.identity (p r : Point) (y : ℝ) :
    (p.det r:ℝ) = 2*r.q*p.signed y - p.q*r.signed (2*y) := by
  unfold Point.det Point.signed
  push_cast
  ring

end Parity251
#print axioms Parity251.Point.real_pos
#print axioms Parity251.Point.reduce
#print axioms Parity251.Point.exact
#print axioms Parity251.Point.identity
