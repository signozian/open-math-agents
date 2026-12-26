import ConstantTail
import FlatCarry

/-!
The last step in the fast-growth case. Once the real increments of
the scaled integral tails are below one, the tail values stabilize.
-/
noncomputable section
namespace Exit251
open Remote251

theorem stop (z : ℕ → ℕ) (m : ℕ) (desc : ∀ i ≥ m, z (i+1) ≤ z i) :
    ∃ n ≥ m, ∀ i ≥ n, z i = z n := by
  classical
  have ex : ∃ t, ∃ i ≥ m, z i = t := ⟨z m,m,le_rfl,rfl⟩
  obtain ⟨n,hn,eq⟩ := Nat.find_spec ex
  refine ⟨n,hn,?_⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    apply le_antisymm ((desc i (hn.trans hi)).trans ih.le)
    rw [eq]
    exact Nat.find_min' ex ⟨i+1,by omega,rfl⟩

theorem settles {q : ℕ → ℕ} {d : ℕ} (hq : Valid q) (hd : 0 < d)
    (hint : Integral q d) (m : ℕ)
    (small : ∀ i ≥ m, (d:ℝ)*tail q (i+1) < d*tail q i+1) :
    ∃ c : ℚ, ∃ n ≥ m, ∀ i ≥ n, (p i:ℝ) = ((q i:ℝ)-1)*c := by
  choose u hu using fun j => tail_integral hq hint j
  have hu0 (i : ℕ) : (0:ℤ) ≤ u i := by
    have e : (0:ℝ) ≤ u i := (hu i) ▸ mul_nonneg (Nat.cast_nonneg _) (enclosure hq i).1
    exact_mod_cast e
  let z (i : ℕ) := (u i).toNat
  have hz (i : ℕ) : (z i:ℝ) = d*tail q i := by
    rw [hu]
    exact_mod_cast Int.toNat_of_nonneg (hu0 i)
  have dec (i : ℕ) (hi : i ≥ m) : z (i+1) ≤ z i := by
    have e := small i hi
    rw [← hz,← hz] at e
    exact Nat.le_of_lt_succ (by exact_mod_cast e)
  obtain ⟨n,hn,stable⟩ := stop z m dec
  refine ⟨(z n:ℚ)/d,n,hn,?_⟩
  intro i hi
  have hum (j : ℕ) (hj : n ≤ j) : (z n:ℝ)/(d:ℝ) = tail q j := by
    rw [← stable j hj,hz,mul_div_cancel_left₀ _ (by positivity)]
  have e := step hq i
  rw [← hum (i+1) (by omega),← hum i hi] at e
  push_cast
  linarith only [e]

end Exit251
#print axioms Exit251.stop
#print axioms Exit251.settles
