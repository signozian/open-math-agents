import EditStability

/-!
Under rationality, spreading out from every finite denominator grid
requires the full leading deletion rate. This is a criterion using
an unproved orbit hypothesis on a more lightly edited series.
-/
noncomputable section
namespace Thin251
open Finset Filter Remote251

def Window (r : ℕ → ℕ) :=
  (∀ᶠ N in atTop, r N ≤ N) ∧
    Tendsto (fun N : ℕ => Real.log ((N:ℝ)+2) / 2^(r N)) atTop (nhds 0)

def OffGrid (s : Schedule) (d : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    ∃ S : Finset ℕ, S ⊆ range N ∧ (1-ε)*N ≤ (S.card:ℝ) ∧ ∀ i ∈ S, s.Away d δ i

def cost (s : Schedule) (r : ℕ → ℕ) (N : ℕ) :=
  (r N:ℝ) * missed s.index (N+r N)

theorem small_error {r : ℕ → ℕ} (hr : Window r)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ N in atTop, allowance N / (2^(r N)*δ) < ε * N := by
  have z := hr.2.eventually_lt_const (by positivity : (0:ℝ) < ε*δ/2000)
  filter_upwards [allowance_le,z,eventually_ge_atTop 1] with N hN small hn
  have p : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change Real.log ((N:ℝ)+2) / 2^(r N) < ε*δ/2000 at small
  rw [div_lt_iff₀ (by positivity)] at small ⊢
  linarith only [hN,mul_lt_mul_of_pos_left small p]

theorem critical {s : Schedule} {r : ℕ → ℕ} {d : ℕ}
    (hr : Window r) (hd : 0 < d) (z : ℤ) (rat : (d:ℝ)*classicalTotal = z)
    (away : OffGrid s d) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, (1-ε)*N < cost s r N := by
  obtain ⟨δ,hδ,off⟩ := away (ε/2) (by positivity)
  filter_upwards [off,hr.1,small_error hr hδ (by positivity : 0 < ε/2)] with N hN hn small
  obtain ⟨S,sub,large,good⟩ := hN
  have b := s.grid_stability d hd z rat N _ hn δ hδ S sub good
  unfold cost
  linarith only [b,large,small]

def Subcritical : Prop :=
  ∀ d : ℕ, 0 < d → ∃ (s : Schedule) (r : ℕ → ℕ) (ε : ℝ), Window r ∧
    0 < ε ∧ OffGrid s d ∧ ∃ᶠ N in atTop, cost s r N ≤ (1-ε)*N

theorem critical_pinned (input : Subcritical) : type_of% @Erdos251.erdos_251 := by
  have h : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
    obtain ⟨s,r,ε,hr,hε,off,thin⟩ := input x.den x.den_pos
    have eq : (x.den:ℝ)*classicalTotal = (x.num:ℝ) := by
      rw [hx,Rat.cast_def]
      field_simp [show (x.den:ℝ) ≠ 0 by exact_mod_cast x.den_nz]
    obtain ⟨N,a,b⟩ := (thin.and_eventually (critical hr x.den_pos x.num eq off ε hε)).exists
    exact b.not_ge a
  change Irrational total
  rw [classicalTotal_eq] at h
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast h)

end Thin251
#print axioms Thin251.small_error
#print axioms Thin251.critical
#print axioms Thin251.critical_pinned
