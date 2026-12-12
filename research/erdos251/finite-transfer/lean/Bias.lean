import Mixture
import Alignment

/-!
Comparison of two weighted expectations in a single finite test. The
first is for an actual count of primes. The second uses a forecast from
earlier gaps. The scheduled implication has the pinned target type.
-/

noncomputable section
namespace Cell251
open Finset Remote251 Alignment251

def Busy (X h k N : ℕ) (hp : 0 < h) (j : Fin X) (D t : ℕ) : Prop :=
  ∃ e m : ℕ, Earlier (anchor X h j t) e k ∧
    e+1 ∈ row (primes X h N hp j) t 1 ∧ e+1+m ∈ row (primes X h N hp j) t 1 ∧
    10*D ≤ 2^m

def small (h k d y : ℕ) : ℝ := by
  classical
  exact if Early y h k d then 0 else 1

def gapTest (X h k d N : ℕ) (hp : 0 < h) (j : Fin X) (D t : ℕ) : ℝ := by
  classical
  exact (if Busy X h k N hp j D t then (1:ℝ) else 0) - small h k d (anchor X h j t)

theorem gap_le (X h k d N : ℕ) (hp : 0 < h) (j : Fin X) (D t : ℕ) :
    gapTest X h k d N hp j D t ≤ challenge X h k d N hp j D t := by
  classical
  have eq : Against X h k d N hp j D t ↔
      Early (anchor X h j t) h k d ∧ Busy X h k N hp j D t := Iff.rfl
  unfold gapTest challenge small
  rw [propext eq]
  split_ifs <;> norm_num
  tauto

theorem finite_comparison (X h k d N c : ℕ) (xp : 0 < X) (hp : 0 < h) (hd : 0 < d)
    (b : Box) (A : ℕ) (ap : 0 < A) (budget : Predictor251.span 0 N c ≤ 10*X)
    (integral : ∀ i, ∃ z : ℤ, (d:ℝ)*G i=z) (n : ℕ) (hn : n=200000) (F : ℝ)
    (mix : Mixture (gapTest X h k d N hp) n (origins X) b 0 A F) :
    F < normalizer n/100 := by
  have pos : ∀ j, 0 ≤ origins X j := fun _ => by unfold origins; positivity
  have root := root_cost (primes X h N hp) (origins X) b A ap pos (uniform_unit X xp)
    (fun j _ => expected_first X h N j b.L xp hp (finite_budget X N c budget))
  exact limit_violation (primes X h N hp)
    (fun j D t => (gap_le X h k d N hp j D t).trans
      (signal_forced X h k d N hp hd integral j D t)) mix root hn

def cellLength (X : ℕ) := X.log2 / 10000
def history (X : ℕ) := Response251.width X.log2
def cutoff (X : ℕ) := Nat.primeCounting (2*X)
def guard (X : ℕ) := 4*X.log2+32

/-- The arithmetic criterion. Earlier prime gaps enter only in the
small-countdown term. The condition on the mean remains open. -/
def Separation : Prop :=
  ∀ B : ℕ, ∃ X ≥ B, ∃ (hp : 0 < cellLength X) (b : Box) (A : ℕ) (F : ℝ),
    0 < A ∧ Predictor251.span 0 (cutoff X) (guard X) ≤ 10*X ∧
    Mixture (gapTest X (cellLength X) (history X) (factor X) (cutoff X) hp)
      200000 (origins X) b 0 A F ∧ normalizer 200000 / 100 ≤ F

theorem fixed_rule (hw : Separation) : type_of% @Erdos251.erdos_251 := by
  change Irrational total
  by_contra fail
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational fail
  let y := x/2
  have repr : classicalTotal=(y.num:ℝ)/(2^0*(y.den:ℝ)) := by
    rw [classicalTotal_eq,hx]
    have eq : (x:ℝ)/2=y := by simp [y]
    rw [eq,Rat.cast_def]; simp
  obtain ⟨B,hB⟩ := absorbs _ y.den_pos
  obtain ⟨X,hX,hp,b,A,F,ap,bd,mix,bad⟩ := hw (B+1)
  obtain ⟨v,hv⟩ := hB X (by omega)
  have integral (i : ℕ) : ∃ z : ℤ, (factor X:ℝ)*G i=z := by
    obtain ⟨z,hz⟩ := integer_at_rank y.num y.den_pos (Nat.zero_le i) repr
    refine ⟨(v:ℤ)*z,?_⟩
    rw [hv,hz]
    push_cast
    field_simp [show (y.den:ℝ) ≠ 0 by exact_mod_cast y.den_nz]
  exact (not_lt_of_ge bad)
    (finite_comparison X (cellLength X) (history X) (factor X) (cutoff X) (guard X)
      (by omega) hp (factor_pos X) b A ap bd integral 200000 rfl F mix)

#print axioms Cell251.gap_le
#print axioms Cell251.finite_comparison
#print axioms Cell251.fixed_rule
end Cell251
