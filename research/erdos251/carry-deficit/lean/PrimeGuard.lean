import SignedRounding

/-!
Only four times the binary length of the scale is appended to
the main run. A polynomial estimate handles the entire remainder
even with an extra multiplier through Q.
-/
noncomputable section
namespace Carry251
open Remote251

def depth (Q p : ℕ) := p-1+Collision251.width Q

def headValue (Q p j i : ℕ) := coeff Q p j*word i (depth Q p)

def bitAt (Q p j i : ℕ) := read (headValue Q p j i) (2^(depth Q p))

variable {Q p j i : ℕ}

theorem Admissible.coeff_linear (a : Admissible Q p j) :
    coeff Q p j ≤ Q*2^(p-1) := by
  have t := a.coeff_bounds.2
  have q := a.lo
  apply le_of_mul_le_mul_right _ a.prime.pos
  apply t.trans
  calc
    Q^2*2^(p-1) = Q*2^(p-1)*Q := by ring
    _ ≤ Q*2^(p-1)*p := Nat.mul_le_mul_left _ q.le

theorem Admissible.tail_bound (a : Admissible Q p j) (b : i ≤ 16*Q) :
    G (i+depth Q p) ≤ 57600*(Q:ℝ)^2 := by
  have q := a.big
  have v := a.hi
  have w := Collision251.width_upper (by omega : 0 < Q)
  have t : ((i+depth Q p:ℕ):ℝ)+2 ≤ 24*(Q:ℝ) := by
    exact_mod_cast (show i+depth Q p+2 ≤ 24*Q by unfold depth; omega)
  have c := pow_le_pow_left₀ (by positivity) t 2
  have r := (Zero251.tail_height (i+depth Q p)).2
  unfold G
  linarith only [r,c,Nat.cast_nonneg (α:=ℝ) (Remote251.p (i+depth Q p))]

theorem Admissible.precision (a : Admissible Q p j) (b : i ≤ 16*Q)
    (n : 1000000 ≤ Q) :
    12*(coeff Q p j:ℝ)*G (i+depth Q p) < 2^(depth Q p) := by
  have q : (691200:ℝ) < Q := by exact_mod_cast (show 691200 < Q by omega)
  have v : (Q:ℝ)^4 ≤ 2^(Collision251.width Q) := by
    exact_mod_cast Collision251.width_lower Q
  have t : (coeff Q p j:ℝ) ≤ Q*2^(p-1) := by exact_mod_cast a.coeff_linear
  have y := mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 12))
    (a.tail_bound b) (G_nonneg _) (by positivity)
  apply lt_of_le_of_lt y
  unfold depth
  rw [pow_add]
  have qp : (0:ℝ) < Q := by linarith only [q]
  have e := mul_lt_mul_of_pos_right q (by positivity : 0 < (Q:ℝ)^3)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left v
    (by positivity : (0:ℝ) ≤ 2^(p-1)))
  linarith only [mul_lt_mul_of_pos_left e (by positivity : (0:ℝ) < 2^(p-1))]

end Carry251
#print axioms Carry251.Admissible.coeff_linear
#print axioms Carry251.Admissible.tail_bound
#print axioms Carry251.Admissible.precision
