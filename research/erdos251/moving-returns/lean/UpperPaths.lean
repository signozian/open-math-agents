import Minimax26
import LatePath

/-!
The constant schedule attains the first height. A second schedule
has a unit prefix followed by all the checked short returns.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

variable {B : ℕ}

theorem unit_upper (p : 1 ≤ B) : Attains B peak := by
  refine ⟨fun _ => 1,⟨monotone_const,fun _ => ⟨le_rfl,p⟩⟩,?_⟩
  intro i h
  refine ⟨1,by decide,le_rfl,?_⟩
  by_cases u : i=57478
  · subst i
    exact ⟨center,by simpa using peak_eq.le⟩
  obtain ⟨z,t⟩ := peak_other h u
  exact ⟨z,by simpa using (t.trans peak_bounds.1).le⟩

theorem switched_upper (p : lateCap ≤ B) : Attains B innerPeak := by
  obtain ⟨G,a,b,c⟩ := latePath.upper rfl
  let H : ℕ → ℕ := fun i => if i < 57478 then 1 else G i
  have m : Monotone H := by
    intro i j d
    unfold H
    split_ifs
    · exact le_rfl
    · have := (b j).1;omega
    · omega
    · exact a d
  have e (i : ℕ) : 1 ≤ H i ∧ H i ≤ B := by
    have t := b i
    unfold H
    split <;> omega
  refine ⟨H,⟨m,e⟩,?_⟩
  intro n v
  by_cases t : n < 57478
  · rw [show H n = 1 from if_pos t]
    refine ⟨1,by decide,le_rfl,?_⟩
    by_cases u : n=34674
    · subst n
      exact ⟨innerCenter,by simpa using innerPeak_eq.le⟩
    obtain ⟨z,f⟩ := innerPeak_other t u
    exact ⟨z,by simpa using (f.trans innerPeak_bounds.1).le⟩
  obtain ⟨q,s,u,z,f⟩ := c n (by omega) v
  rw [show H n = G n from if_neg t]
  exact ⟨q,s,u,z,(f.trans innerPeak_bounds.1).le⟩

theorem before_switch (p : 1 ≤ B) (w : B < lateCap) :
    Exact B peak :=
  ⟨force_at latePath (by decide) w peak_here peak_bounds.2,unit_upper p⟩

theorem exact_switch (p : 1 ≤ B) : Forces B peak ↔ B < lateCap := by
  constructor
  · intro h
    by_contra! f
    exact separated_peaks.not_ge (compare_values h (switched_upper f))
  exact fun w => (before_switch p w).1

end Parity251
#print axioms Parity251.unit_upper
#print axioms Parity251.switched_upper
#print axioms Parity251.before_switch
#print axioms Parity251.exact_switch
