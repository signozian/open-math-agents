import PivotDigit

/-!
A criterion for the exact prime target as well as for increasing lists
that contain all primes. Existence of layouts is a separate condition.
-/
noncomputable section
namespace Semi251

theorem contains_below {a : ℕ → ℕ} (inc : StrictMono a)
    (incl : ∀ p, Nat.Prime p → p ∈ Set.range a) : Below a := by
  have ex (i : ℕ) : ∃ j, a j = Remote251.p i :=
    incl _ (Nat.prime_nth_prime i)
  choose f hf using ex
  have bound (n : ℕ) : n ≤ f n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have up := Remote251.p_strictMono (Nat.lt_succ_self n)
      rw [← hf, ← hf] at up
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (inc.lt_iff_lt.mp up))
  intro i
  rw [← hf i]
  exact inc.monotone (bound i)

theorem irrational_inner (x : ℝ)
    (h : ∀ M : ℕ, ∃ n r : ℕ, M ≤ r ∧ Inner x n r 0) : Irrational x := by
  by_contra rat
  obtain ⟨q,hq⟩ := exists_rat_of_not_irrational rat
  obtain ⟨n,r,big,z,lo,hi⟩ := h q.den
  let u : ℤ := 2^n*q.num - z*q.den
  have d : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have eq : (q.den:ℝ)*(2^n*x-z) = (u:ℝ) := by
    rw [hq, Rat.cast_def]
    unfold u
    push_cast
    field_simp
  have pos : (0:ℝ) < (2:ℝ)^r * u := by
    rw [← eq]
    norm_num at lo
    linarith only [mul_le_mul_of_nonneg_left lo d.le,d]
  have up : (2:ℝ)^r * u < q.den := by
    rw [← eq]
    norm_num at hi
    linarith only [mul_le_mul_of_nonneg_left hi d.le,d]
  have upos : (0:ℤ) < u := by
    exact_mod_cast (pos_of_mul_pos_right pos (by positivity : (0:ℝ) ≤ 2^r))
  have one : (1:ℝ) ≤ u := by exact_mod_cast (show (1:ℤ) ≤ u by omega)
  have lim : (q.den:ℝ) ≤ 2^r := by exact_mod_cast big.trans Nat.lt_two_pow_self.le
  exact up.not_ge (lim.trans (le_mul_of_one_le_right (by positivity) one))

def ZeroLayouts (a : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, ∃ n r : ℕ, M ≤ r ∧ Nonempty (Layout a n r 0)

theorem criterion {a : ℕ → ℕ} (ha : Below a) (h : ZeroLayouts a) :
    Irrational (∑' j : ℕ, (a j:ℝ)/2^(j+1)) := by
  rw [← start_eq]
  apply irrational_inner
  intro M
  obtain ⟨n,r,hr,⟨s⟩⟩ := h M
  exact ⟨n,r,hr,s.read ha⟩

theorem prime_pinned (h : ZeroLayouts Remote251.p) : type_of% @Erdos251.erdos_251 := by
  have irr : Irrational Remote251.classicalTotal := criterion (fun _ => le_rfl) h
  rw [Remote251.classicalTotal_eq] at irr
  change Irrational Remote251.total
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast irr)

end Semi251
#print axioms Semi251.contains_below
#print axioms Semi251.criterion
#print axioms Semi251.prime_pinned
