import ExactDisplacement

/-!
A run of omissions starting at r realizes the difference of two
actual prime tails, measured on the dyadic scale of rank r.
-/
noncomputable section
namespace LocalShift251
open Finset Remote251 Zero251 Erase251

theorem clean_prefix {A : Finset ℕ} {j : ℕ} (h : ∀ i < j, i ∉ A) (x : ℝ) :
    excess A x j = (2:ℝ)^j*(x-classicalTotal) := by
  induction j with
  | zero => simp [excess,walk,T,pre,classicalTotal_eq]
  | succ j ih =>
    rw [keep_step (h j (by omega)),ih (fun i m => h i (by omega)),pow_succ']
    ring

theorem dropped_run {A : Finset ℕ} {r e : ℕ}
    (h : ∀ i, r ≤ i → i < r+e → i ∈ A) (x : ℝ) :
    walk A x (r+e) = walk A x r := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [← Nat.add_assoc,walk,if_pos (h _ (by omega) (by omega))]
    exact ih (fun i l b => h _ l (by omega))

theorem interval_shift {r e w : ℕ} (b : e ≤ w) :
    (2:ℝ)^r*(front (Ico r (r+e)) (r+w) - classicalTotal) =
      T (r+e)-T r := by
  let A := Ico r (r+e)
  have c : ∀ i < r, i ∉ A := by
    intro i l h
    exact l.not_ge (mem_Ico.mp h).1
  have s : ∀ i, r ≤ i → i < r+e → i ∈ A := fun _ a z => mem_Ico.mpr ⟨a,z⟩
  have t : front A (r+w) = front A (r+e) := by
    apply unchanged (by omega)
    exact fun _ a _ g => (mem_Ico.mp g).2.not_ge a
  rw [t,← clean_prefix c,excess,← dropped_run s,terminal]

theorem positive_difference {r e : ℕ} (p : 0 < e) : 0 < T (r+e)-T r := by
  have m : StrictMono T := strictMono_nat_of_lt_succ fun i => by
    rw [← sub_pos,progress]
    exact G_pos i
  exact sub_pos.mpr (m (by omega))

theorem shift_le {r e w : ℕ} (b : e ≤ w) :
    T (r+e)-T r ≤ 100*((r:ℝ)+w+2)^2 := by
  have q : ((r+e:ℕ):ℝ)+2 ≤ (r:ℝ)+w+2 := by
    push_cast
    gcongr
  have g := pow_le_pow_left₀ (by positivity) q 2
  linarith only [(tail_height (r+e)).2,(tail_height r).1,g]

end LocalShift251
#print axioms LocalShift251.clean_prefix
#print axioms LocalShift251.dropped_run
#print axioms LocalShift251.interval_shift
#print axioms LocalShift251.positive_difference
#print axioms LocalShift251.shift_le
