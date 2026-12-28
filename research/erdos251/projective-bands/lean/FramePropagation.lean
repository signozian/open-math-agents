import StartFrame

/-!
The four-row identity propagates a strict increment forever
if the tail is tracked. It would also propagate one fixed
fractional linear rule, already shown to be impossible.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {n N : ℕ} {f : ℕ → Point}

structure Tracked (f : ℕ → Point) (N : ℕ) : Prop where
  big : 1000000000000 ≤ N
  ok : ∀ n ≥ N, (f n).tracks n

theorem Tracked.ratio (h : Tracked f N) (l : N ≤ n) :
    sameRatio (refSum n) (refSum (n+1)) (refSum (n+2)) (refSum (n+3))
      (f n).value (f (n+1)).value (f (n+2)).value (f (n+3)).value :=
  four_rows (h.big.trans l) (h.ok _ l) (h.ok _ (by omega)) (h.ok _ (by omega))
    (h.ok _ (by omega))

theorem Tracked.weak (h : Tracked f N) (l : N ≤ n) :
    (f n).value ≤ (f (n+1)).value :=
  Link.weak (n:=n) ⟨le_rfl,by omega,by omega,h.ok _ l,h.ok _ (by omega)⟩ (h.big.trans l)

theorem Tracked.around (h : Tracked f N) (l : N ≤ n)
    (s : (f (n+1)).value < (f (n+2)).value) :
    (f n).value < (f (n+1)).value ∧ (f (n+2)).value < (f (n+3)).value :=
  (h.ratio l).positive (reference_strict (by omega)) (reference_strict (by omega))
    (reference_strict (by omega)) (h.weak l) s (h.weak (by omega))

theorem Tracked.no_increase (h : Tracked f N) (l : N ≤ n)
    (s : (f (n+1)).value < (f (n+2)).value) : False := by
  have left := (h.around l s).1
  obtain ⟨F,g,a,b,c⟩ := start_frame n left s
  have follow (m : ℕ) (v : n ≤ m) :
      F.on (refSum m) (f m).value ∧ F.on (refSum (m+1)) (f (m+1)).value ∧
      F.on (refSum (m+2)) (f (m+2)).value ∧ (f m).value < (f (m+1)).value ∧
      (f (m+1)).value < (f (m+2)).value := by
    induction m,v using Nat.le_induction with
    | base => exact ⟨a,b,c,left,s⟩
    | succ m hm ih =>
      obtain ⟨a',b',c',x,y⟩ := ih
      exact ⟨b',c',Frame.extend g a' b' c' x y (h.ratio (l.trans hm)),
        y,(h.around (l.trans hm) y).2⟩
  exact Frame.impossible g n f (fun m v => ⟨h.ok _ (l.trans v),(follow m v).1⟩)

theorem Tracked.constant (h : Tracked f N) (l : N+1 ≤ n) :
    (f n).value = (f (N+1)).value := by
  induction n,l using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have w : ¬ (f n).value < (f (n+1)).value := by
      intro p
      exact h.no_increase (n:=n-1) (by omega)
        (by rwa [show n-1+1=n by omega,show n-1+2=n+1 by omega])
    exact ((le_of_not_gt w).antisymm (h.weak (by omega))).trans ih

end Projective251
#print axioms Projective251.Tracked.ratio
#print axioms Projective251.Tracked.weak
#print axioms Projective251.Tracked.around
#print axioms Projective251.Tracked.no_increase
#print axioms Projective251.Tracked.constant
