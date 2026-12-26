import PuncturedWord

/-!
The radius used here is intentionally generous. A much smaller local
terminal bound may be supplied to the finite gate theorem instead.
-/
noncomputable section
namespace Info251
open Remote251 Zero251 Filter

variable {i m d H : ℕ} {u : ℤ}

theorem nearby_integer (hit : Gate (offsets i u) m d H)
    (small : |T (i+m)-u| ≤ H) :
    ∃ z : ℤ, |(d:ℝ)*T i - z| ≤ 2*d*H*radius m := by
  obtain ⟨q,hq⟩ := hit
  have g : |(d:ℝ)*horner (offsets i u) m - 2^m*q| ≤ (d:ℝ)*H := by
    exact_mod_cast hq
  have t := abs_le.mp g
  have h := abs_le.mp small
  have e := congrArg (fun z : ℝ => (d:ℝ)*z) (window_exact i m u)
  have y := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) d)
  have x := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α:=ℝ) d)
  refine ⟨q+d*u, ?_⟩
  push_cast
  rw [radius,mul_one_div,le_div_iff₀ (by positivity),← abs_of_pos
    (show 0 < (2:ℝ)^m by positivity),← abs_mul]
  exact abs_le.mpr ⟨by linarith only [t.1,e,x], by linarith only [t.2,e,y]⟩

theorem cap_at_cut (h : i ≤ m) : |T (i+m)-(0:ℤ)| ≤ cap m := by
  rw [Int.cast_zero,sub_zero,abs_of_nonneg (tail_height _).1]
  apply le_trans (tail_height _).2
  unfold cap
  push_cast
  gcongr
  linarith only [show (i:ℝ) ≤ m by exact_mod_cast h]

def Rejection : Prop :=
  ∀ d : ℕ, 0 < d → ∀ i : ℕ, ∃ m ≥ i,
    ¬Gate (offsets i 0) m d (cap m)

theorem eventually_missed (h : Irrational classicalTotal) (hd : 0 < d) (i : ℕ) :
    ∀ᶠ m in atTop, ¬Gate (offsets i 0) m d (cap m) := by
  have t : Irrational (T i) := by
    rw [T,← classicalTotal_eq]
    exact_mod_cast (h.natCast_mul (m := 2^i) (by positivity)).sub_natCast (pre i)
  have g := margin_positive (t.natCast_mul (m := d) hd.ne')
  filter_upwards [eventually_ge_atTop i, (loss_limit d).eventually_lt_const g] with m hi sm hit
  obtain ⟨z,hz⟩ := nearby_integer hit (cap_at_cut hi)
  have w := (away _ z).trans hz
  unfold loss at sm
  linarith only [w,sm,radius_pos m]

theorem reject_iff : Irrational total ↔ Rejection := by
  constructor
  · intro h d hd i
    have irr := sufficient (pinned_iff.mp h)
    exact ((eventually_ge_atTop i).and (eventually_missed irr hd i)).exists
  · intro test
    have ir : Irrational classicalTotal := by
      by_contra h
      obtain ⟨q,eq⟩ := exists_rat_of_not_irrational h
      obtain ⟨m,hm,fail⟩ := test q.den q.den_pos 0
      have grid : (q.den:ℝ)*classicalTotal = (q.num:ℝ) := by
        rw [eq,Rat.cast_def]
        field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
      exact fail (gate_forced grid (fun _ _ => rfl) (cap_at_cut hm))
    rw [classicalTotal_eq] at ir
    exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast ir)

theorem pinned_rejection : (type_of% @Erdos251.erdos_251) ↔ Rejection :=
  reject_iff

end Info251
#print axioms Info251.nearby_integer
#print axioms Info251.eventually_missed
#print axioms Info251.pinned_rejection
