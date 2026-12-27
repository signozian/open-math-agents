import LongRounding

/-!
A dyadic sequence of scales works for every integer multiplier
through an exponential bound, using the same scales for all of them.
-/
noncomputable section
namespace Carry251

variable {x : ℝ} {Q b c : ℕ} {a z : ℤ}

theorem Approx.narrow (g : Approx x Q b a) (l : c ≤ 2^(8*Q)) (p : 0 < Q) :
    |(c:ℝ)*(b*x-a)| < 1/2 := by
  have t : 2*(c:ℝ) ≤ 2^(15*Q) := by
    exact_mod_cast (calc
      2*c ≤ 2^(8*Q+1) := by rw [pow_succ']; exact Nat.mul_le_mul_left _ l
      _ ≤ 2^(15*Q) := Nat.pow_le_pow_right (by decide) (by omega))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  linarith only [g.close,mul_le_mul_of_nonneg_right t (abs_nonneg ((b:ℝ)*x-a))]

theorem Approx.same (f : Approx x Q b a) (g : Approx x (2*Q) c z) (p : 0 < Q) :
    (c:ℝ)*a = (b:ℝ)*z := by
  have l := f.narrow (by rw [show 8*Q=4*(2*Q) by omega]; exact g.bounded : c ≤ 2^(8*Q)) p
  have u := g.narrow (f.bounded.trans
    (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
  have t := (abs_sub _ _).trans_lt (add_lt_add l u)
  have key : |(((c:ℤ)*a-(b:ℤ)*z:ℤ):ℝ)| < 1 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [abs_lt.mp t]
  exact_mod_cast sub_eq_zero.mp (Info251.cast_zero key)

theorem Approx.incompatible (f : Approx x Q b a) (hx : Irrational x)
    (p : 0 < Q)
    (along : ∀ t : ℕ, ∃ c : ℕ, ∃ z : ℤ, Approx x (2^t*Q) c z) : False := by
  have nz : (b:ℝ)*x ≠ a := (hx.natCast_mul f.positive.ne').ne_int _
  let u := |(b:ℝ)*x-a|
  have up : 0 < u := abs_pos.mpr (sub_ne_zero.mpr nz)
  have ray (t : ℕ) : ∃ c : ℕ, ∃ z : ℤ, Approx x (2^t*Q) c z ∧ (c:ℝ)*a=(b:ℝ)*z := by
    induction t with
    | zero => exact ⟨b,a,by simpa using f,rfl⟩
    | succ t ih =>
      obtain ⟨v,y,h,d⟩ := ih
      obtain ⟨w,r,g⟩ := along (t+1)
      refine ⟨w,r,g,?_⟩
      rw [pow_succ',mul_assoc] at g
      have e := h.same g (by positivity)
      apply mul_left_cancel₀ (by exact_mod_cast h.positive.ne' : (v:ℝ) ≠ 0)
      linear_combination (w:ℝ)*d+(b:ℝ)*e
  obtain ⟨t,s⟩ := exists_nat_gt (b/u)
  obtain ⟨c,z,g,e⟩ := ray t
  have cp : (1:ℝ) ≤ c := by exact_mod_cast g.positive
  have y : (c:ℝ)*u=b*|(c:ℝ)*x-z| := by
    have eq : (c:ℝ)*(b*x-a) = (b:ℝ)*(c*x-z) := by linarith only [e]
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b)] using congrArg abs eq
  have r : (t:ℝ) ≤ 2^(15*(2^t*Q)) := by
    have d : 2^t ≤ 2^t*Q := Nat.le_mul_of_pos_right _ p
    have e := Nat.lt_two_pow_self (n:=t)
    exact_mod_cast (show t ≤ 2^(15*(2^t*Q)) by
      exact e.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have k := mul_le_mul_of_nonneg_right cp up.le
  rw [one_mul,y] at k
  rw [div_lt_iff₀ up] at s
  have v := mul_le_mul r k up.le (by positivity)
  linarith only [s,v,mul_le_mul_of_nonneg_left g.close.le (Nat.cast_nonneg (α:=ℝ) b)]

theorem good_scales (hx : Irrational x) (N : ℕ) :
    ∃ t ≥ N, Band x (2^t) := by
  by_contra! bad
  obtain ⟨b,a,f⟩ := failed (bad N le_rfl)
  apply f.incompatible hx (by positivity)
  intro t
  rw [← pow_add]
  exact failed (bad _ (by omega))

end Carry251
#print axioms Carry251.Approx.narrow
#print axioms Carry251.Approx.same
#print axioms Carry251.Approx.incompatible
#print axioms Carry251.good_scales
