import QuadraticGaps

/-!
The scalar test has arbitrarily late quadratic gaps exactly for the
irrational alternative. The implication to a pair statistic needs
only the stated eventual existence of masks, proved in the paper.
-/
noncomputable section
namespace Peak251
open Remote251 Zero251 Filter

theorem periodic_no_gaps {t : ℕ} (p : 0 < t) {P : ℕ → Prop}
    (h : ∀ᶠ e in atTop, t ∣ e → P e) : ¬ Gaps P := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  intro empty
  obtain ⟨a,b,off⟩ := empty (N+t+12)
  let k := a/t + 1
  have low : a < t*k := by
    have ht := Nat.mod_lt a p
    have eq := Nat.mod_add_div a t
    unfold k
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have high : t*k ≤ a+t := by
    unfold k
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le a t) _
  have len : 6*(t*k) ≤ a^2 := by nlinarith
  exact off _ low len (hN _ (by omega) (dvd_mul_right ..))

theorem rational_no_gaps {q : ℚ} (eq : classicalTotal = (q:ℝ))
    {P : ℕ → Prop} (hit : ∀ᶠ e in atTop, Signal e → P e) :
    ¬ Gaps P := by
  obtain ⟨j,D,_,od,dpos,per⟩ := signal_period eq
  apply periodic_no_gaps (Nat.totient_pos.mpr dpos)
  filter_upwards [hit,per] with e h p div
  obtain ⟨t,rfl⟩ := div
  apply h
  apply p.mpr
  have c := (Nat.ModEq.pow_totient od).pow t
  rw [← Nat.pow_mul,one_pow] at c
  simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using Nat.modEq_iff_dvd.mp c.symm

theorem gap_test {P : ℕ → Prop} (no : ∀ e : ℕ, 0 < e → P e → Signal e)
    (supply : ∀ᶠ e in atTop, Signal e → P e) :
    (type_of% @Erdos251.erdos_251) ↔ Gaps P := by
  change Irrational total ↔ _
  constructor
  · intro irr N
    obtain ⟨a,b,f⟩ := irrational_gaps (sufficient (pinned_iff.mp irr)) N
    exact ⟨a,b,fun i h l t => f _ h l (no _ (by omega) t)⟩
  · intro empty
    have ir : Irrational classicalTotal := by
      by_contra rat
      obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
      exact rational_no_gaps eq supply empty
    rw [classicalTotal_eq] at ir
    exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast ir)

theorem pinned_signal : (type_of% @Erdos251.erdos_251) ↔ Gaps Signal :=
  gap_test (fun _ _ x => x) (Eventually.of_forall fun _ x => x)

theorem pinned_pair (supply : ∀ᶠ e in atTop, Signal e → Witness e) :
    (type_of% @Erdos251.erdos_251) ↔ Gaps Witness :=
  gap_test (fun _ => witness_signal) supply

end Peak251
#print axioms Peak251.periodic_no_gaps
#print axioms Peak251.rational_no_gaps
#print axioms Peak251.gap_test
#print axioms Peak251.pinned_signal
#print axioms Peak251.pinned_pair
