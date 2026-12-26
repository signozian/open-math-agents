import FinitePlateau
import SurplusCost

/-!
A comparison using finite prime positions. The cover may include
extra translations. It must contain every start admitting the code
at the stated budget, even when the observed count is low.
-/
noncomputable section
namespace Exit251
open Remote251 Finset

structure Trial (q : ℕ → ℕ) (d : ℕ) where
  B : ℕ
  k : ℕ
  r : ℕ
  l : ℕ
  start : ℕ → ℕ
  S : Finset ℕ
  E : Finset ℕ
  count : ℕ → ℝ
  w : ℕ → ℝ
  K : ℝ
  D : ℝ
  cap : ℝ
  large : 2 ≤ B
  subset : E ⊆ S
  weight : ∀ v ∈ S, 0 ≤ w v
  threshold : 0 ≤ K
  margin : 0 ≤ D
  flat : ∀ v ∈ S, K < count v → Flat q B (start v) (k+1+r+(l+1))
  room : ∀ v ∈ S, K < count v →
    (p (start v+(k+1+r+(l+1))):ℝ) < (B:ℝ)^l
  size : ∀ v ∈ S, K < count v → v ∉ E → budget B (start v) k r l ≤ cap
  cover : ∀ v ∈ S, Fits B d (start v) k cap → v ∈ E
  gain : D + K*(∑ v ∈ S, w v) ≤ ∑ v ∈ S, w v * count v
  price : E.card * (∑ v ∈ S, (w v)^2)^2 * (∑ v ∈ S, (count v)^4) < D^4

theorem Trial.excludes {q : ℕ → ℕ} {d : ℕ} (a : Trial q d)
    (hq : Valid q) (hd : 0 < d) : ¬ Integral q d := by
  intro h
  apply a.price.not_ge
  apply excess_to_count a.S a.E a.w a.count a.K a.D a.subset a.weight
    a.threshold a.margin _ a.gain
  intro v hv no
  by_contra! high
  obtain ⟨r,hr,z,stepZ,paid⟩ :=
    finite_code hq a.large hd h (a.flat v hv high) (a.room v hv high)
  exact no (a.cover v hv ⟨r,hr,z,stepZ,paid.trans (a.size v hv high no)⟩)

theorem trials {q : ℕ → ℕ} (hq : Valid q)
    (samples : ∀ d, 0 < d → Nonempty (Trial q d)) : Irrational (tail q 0) := by
  by_contra rat
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
  obtain ⟨s⟩ := samples x.den x.den_pos
  apply s.excludes hq x.den_pos
  refine ⟨x.num,?_⟩
  have hp : 0 < (x.den:ℝ) := by exact_mod_cast x.den_pos
  rw [hx,Rat.cast_def]
  field_simp

theorem trials_pinned (samples : ∀ d, 0 < d → Nonempty (Trial (fun _ => 2) d)) :
    type_of% @Erdos251.erdos_251 := by
  have h := trials (q := fun _ => 2) (fun _ => le_rfl) samples
  rw [constant_two,classicalTotal_eq] at h
  change Irrational total
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast h)

end Exit251
#print axioms Exit251.Trial.excludes
#print axioms Exit251.trials
#print axioms Exit251.trials_pinned
