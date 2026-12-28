import PackingPairs

/-!
If there are more hits than four times the radius times the
length, one hit occurs within the reciprocal frequency. The
constant does not depend on the number of coordinates.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def Joint {ι : Type*} (X : ι → ℝ) (r : ℝ) (m : ℕ) :=
  ∀ i : ι, inside ((m:ℝ)*X i) r

def times {ι : Type*} (X : ι → ℝ) (r : ℝ) (M : ℕ) :=
  (Icc 1 M).filter (Joint X r)

variable {ι : Type*} {X : ι → ℝ} {r c : ℝ} {M : ℕ}

theorem joint_spans (a : 0 ≤ r) (b : 4*r < c)
    (f : ∀ n : ℕ, 0 < n → n ≤ M → Joint X r n → 1 < (n:ℝ)*c) :
    Spans (times X r M) c := by
  intro i hi j hj k hk p q
  obtain ⟨_,g⟩ := mem_filter.mp hj
  obtain ⟨h,l⟩ := mem_filter.mp hk
  have w := (mem_Icc.mp h).2
  have m : Joint X r i := by
    rcases mem_insert.mp hi with e|e
    · subst i
      exact fun _ => ⟨0,by simpa using a⟩
    exact (mem_filter.mp e).2
  have pos : (0:ℝ) < (k-i:ℕ) := by exact_mod_cast (show 0 < k-i by omega)
  by_contra! no
  have lim : ((k-i:ℕ):ℝ)*(2*r)<1 := by
    linarith only [no,mul_lt_mul_of_pos_left b pos]
  have t : Joint X r (min (j-i) (k-j)) := by
    intro o
    apply triple_short (t:=0) a p q lim
    · simpa only [add_zero] using m o
    · simpa only [add_zero] using g o
    · simpa only [add_zero] using l o
  have y := f _ (by omega) (by omega) t
  have u : 2*((min (j-i) (k-j):ℕ):ℝ) ≤ (↑(k-i:ℕ):ℝ) :=
    by exact_mod_cast (show 2*min (j-i) (k-j) ≤ k-i by omega)
  linarith only [mul_le_mul_of_nonneg_right u (by linarith only [a,b] : 0 ≤ c),y,no]

theorem joint_envelope (a : 0 ≤ r) (b : 4*r < c) (p : 0 < M)
    (f : ∀ n : ℕ, 0 < n → n ≤ M → Joint X r n → 1 < (n:ℝ)*c) :
    ((times X r M).card:ℝ) < M*c := by
  have d : 0 < c := by linarith only [a,b]
  rcases (times X r M).eq_empty_or_nonempty with e|e
  · rw [e,card_empty,Nat.cast_zero]
    positivity
  apply pack_positive _ d _ _ (joint_spans a b f) e
  · exact fun i h => (mem_Icc.mp (mem_filter.mp h).1).2
  intro i h
  obtain ⟨v,t⟩ := mem_filter.mp h
  exact f i (mem_Icc.mp v).1 (mem_Icc.mp v).2 t

theorem initial_envelope {x : ℝ} (a : 0 ≤ r) (b : 4*r < c) (p : 0 < M)
    (f : ∀ n : ℕ, 0 < n → n ≤ M → inside (n*x) r → 1 < (n:ℝ)*c) :
    (countZero x r M:ℝ) < M*c := by
  have h := joint_envelope (X:=fun _ : Unit => x) a b p
    (fun n l t w => f n l t (w ()))
  have e : times (fun _ : Unit => x) r M = (Icc 1 M).filter (fun i : ℕ => inside (i*x) r) := by
    ext i
    simp [times,Joint]
  rw [e] at h
  exact h

end Return251
#print axioms Return251.joint_spans
#print axioms Return251.joint_envelope
#print axioms Return251.initial_envelope
