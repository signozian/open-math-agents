import SlowTails

/-!
Cofinal hits on a short relative interval characterize the exact
question. The lower bound on the replacement here is relative to the
prime itself. The separate gap theorem checks strict insertion order.
-/
noncomputable section
namespace Info251
open Remote251 Zero251 Filter

def Returns (d h : ℕ) (ε : ℝ) : Prop :=
  ∀ N : ℕ, ∃ i ≥ N, ∃ z : ℤ, (1-ε)*p i < (z:ℝ) ∧ (z:ℝ) < p i ∧ Pass i h d z

variable {d D i h : ℕ} {ε : ℝ}

theorem Returns.exact (y : Returns d h ε) (hd : 0 < d) (u : ε ≤ 1) (N : ℕ) :
    Grid d ∧ ∃ i ≥ N, ∃ z : ℤ, joined i h z = classicalTotal := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (exact_collapse hd)
  obtain ⟨j,jr,z,l,r,t⟩ := y (max (max n N) h)
  have pos : 0 < (z:ℝ) := lt_of_le_of_lt
    (mul_nonneg (sub_nonneg.mpr u) (Nat.cast_nonneg _)) l
  have b : |(z:ℝ)| ≤ 3*cap (3*j) := by
    rw [abs_of_pos pos]
    have m : (p j:ℝ) ≤ T j := sub_nonneg.mp (G_nonneg j)
    refine r.le.trans (m.trans ((tail_height j).2.trans ?_))
    unfold cap
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨g,e⟩ := (hn j (by omega) h (by omega) z b).mp t
  exact ⟨g,j,by omega,z,(joined_iff ..).mpr e⟩

theorem return_law (hd : 0 < d) (hp : 0 < h)
    (red : Reduced D (T i)) (odd : Nat.Coprime 2 D) (e : 0 < ε) (u : ε ≤ 1) :
    Returns d h ε ↔ Grid d ∧ (D:ℤ) ∣ 2^h-1 := by
  constructor
  · intro y
    obtain ⟨g,j,hj,w⟩ := y.exact hd u i
    exact ⟨g,(integer_extension red odd hj).mp w⟩
  · rintro ⟨g,per⟩ N
    obtain ⟨j,l,b,t⟩ := close_return h (max (max N h) i) hp e u
    obtain ⟨z,eq⟩ := (integer_extension red odd (by omega : i ≤ j)).mpr per
    rw [← (joined_iff ..).mp eq] at b t
    exact ⟨j,by omega,z,b,t,exact_pass (by omega) (by omega) eq g⟩

theorem pinned_returns (e : 0 < ε) (u : ε ≤ 1) :
    (type_of% @Erdos251.erdos_251) ↔ ∀ d : ℕ, 0 < d → ∀ h : ℕ, 0 < h → ¬Returns d h ε := by
  change Irrational total ↔ _
  constructor
  · intro x d hd h _ y
    have gx := sufficient (pinned_iff.mp x)
    obtain ⟨z,eq⟩ := (y.exact hd u 0).1
    exact (gx.natCast_mul hd.ne').ne_int z eq
  · intro test
    have ir : Irrational classicalTotal := by
      by_contra no
      obtain ⟨q,eq⟩ := exists_rat_of_not_irrational no
      obtain ⟨i,D,_,odd,r,_⟩ := stable_denominator eq
      have g : Grid q.den := by
        refine ⟨q.num,?_⟩
        rw [eq,Rat.cast_def]
        field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
      have red := r i le_rfl
      have per : (D:ℤ) ∣ 2^D.totient-1 := by
        simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
          Nat.modEq_iff_dvd.mp (Nat.ModEq.pow_totient odd).symm
      have pos := Nat.totient_pos.mpr red.1
      exact test q.den q.den_pos D.totient pos
        ((return_law q.den_pos pos red odd e u).mpr ⟨g,per⟩)
    rw [classicalTotal_eq] at ir
    exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast ir)

end Info251
#print axioms Info251.Returns.exact
#print axioms Info251.return_law
#print axioms Info251.pinned_returns
