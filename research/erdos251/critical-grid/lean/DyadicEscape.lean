import CutGrid

/-!
A real number with all sufficiently late dyadic multiples strictly
inside the quarter neighborhoods of the integers is dyadic. We use
the contrapositive at arbitrary starting ranks.
-/
noncomputable section
namespace Limit251

theorem near_double {x : ℝ} {a b : ℤ}
    (u : |x-a| < 1/4) (v : |2*x-b| < 1/4) : b = 2*a := by
  by_contra h
  have e : (1:ℝ) ≤ |(b:ℝ)-2*a| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  have l := abs_lt.mp u
  have r := abs_lt.mp v
  apply e.not_gt
  rw [abs_lt]
  constructor <;> linarith only [l,r]

theorem arbitrarily_far {x : ℝ} (h : Irrational x) (N : ℕ) :
    ∃ n ≥ N, ∀ z : ℤ, 1/4 ≤ |2^n*x-z| := by
  by_contra! fail
  have get (i : ℕ) : ∃ z : ℤ, |(2:ℝ)^i*(2^N*x)-z| < 1/4 := by
    rw [← mul_assoc,← pow_add]
    exact fail _ (by omega)
  choose a ha using get
  have seq (i : ℕ) : (a i:ℝ) = 2^i*(a 0:ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have v := ha (i+1)
      rw [pow_succ',mul_assoc] at v
      rw [near_double (ha i) v]
      push_cast
      rw [ih,pow_succ',mul_assoc]
  have irr : Irrational ((2:ℝ)^N*x) := by
    exact_mod_cast h.natCast_mul (m := (2:ℕ)^N) (by positivity)
  have p : 0 < |(2:ℝ)^N*x-a 0| :=
    abs_pos.mpr (sub_ne_zero.mpr (irr.ne_int _))
  obtain ⟨i,b⟩ := pow_unbounded_of_one_lt ((1:ℝ)/4/|(2:ℝ)^N*x-a 0|) (by norm_num : (1:ℝ)<2)
  have w := ha i
  rw [seq,← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^i)] at w
  exact w.not_ge ((div_lt_iff₀ p).mp b).le

theorem five (x : ℝ) (h : Irrational x) (K : ℕ) :
    ∃ k ≥ K, ∃ j : ℕ, j < 5 ∧ ∀ z : ℤ, 1/4 ≤ |2^(5*k+j)*x-z| := by
  obtain ⟨n,hn,p⟩ := arbitrarily_far h (5*K)
  exact ⟨n/5,by omega,n%5,by omega,by rw [Nat.div_add_mod]; exact p⟩

end Limit251
#print axioms Limit251.near_double
#print axioms Limit251.arbitrarily_far
#print axioms Limit251.five
