import DurationBound

/-!
On a finite strip of consecutive approximations an interior
strict step propagates to both ends. The same frame then
controls the last point and yields an explicit duration bound.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

structure Strip (f : ℕ → Point) (n j : ℕ) : Prop where
  large : 1000000000000 ≤ n
  ok : ∀ i, n ≤ i → i ≤ j → (f i).tracks i

variable {i n j : ℕ} {f : ℕ → Point}

theorem Strip.weak (h : Strip f n j) (l : n ≤ i) (r : i < j) :
    (f i).value ≤ (f (i+1)).value :=
  Link.weak (n:=i) ⟨le_rfl,by omega,by omega,h.ok _ l r.le,h.ok _ (by omega) r⟩
    (h.large.trans l)

theorem Strip.ratio (h : Strip f n j) (l : n ≤ i) (r : i+3 ≤ j) :
    sameRatio (refSum i) (refSum (i+1)) (refSum (i+2)) (refSum (i+3))
      (f i).value (f (i+1)).value (f (i+2)).value (f (i+3)).value :=
  four_rows (h.large.trans l) (h.ok _ l (by omega)) (h.ok _ (by omega) (by omega))
    (h.ok _ (by omega) (by omega)) (h.ok _ (by omega) r)

theorem Strip.around (h : Strip f n j) (l : n ≤ i) (r : i+3 ≤ j)
    (a : (f (i+1)).value < (f (i+2)).value) :
    (f i).value < (f (i+1)).value ∧ (f (i+2)).value < (f (i+3)).value :=
  (h.ratio l r).positive (reference_strict (by omega)) (reference_strict (by omega))
    (reference_strict (by omega)) (h.weak l (by omega)) a (h.weak (by omega) (by omega))

theorem Strip.follow (h : Strip f n j) {F : Frame} (g : F.good ≠ 0)
    (a : F.on (refSum n) (f n).value) (b : F.on (refSum (n+1)) (f (n+1)).value)
    (c : F.on (refSum (n+2)) (f (n+2)).value)
    (left : (f n).value < (f (n+1)).value) (s : (f (n+1)).value < (f (n+2)).value)
    (m : ℕ) (v : n ≤ m) (r : m+2 ≤ j) :
      F.on (refSum m) (f m).value ∧ F.on (refSum (m+1)) (f (m+1)).value ∧
      F.on (refSum (m+2)) (f (m+2)).value ∧ (f m).value < (f (m+1)).value ∧
      (f (m+1)).value < (f (m+2)).value ∧ (f (n+2)).value ≤ (f (m+2)).value := by
    induction m,v using Nat.le_induction with
    | base => exact ⟨a,b,c,left,s,le_rfl⟩
    | succ m hm ih =>
      obtain ⟨a',b',c',x,y,z⟩ := ih (by omega)
      have u := (h.around hm r y).2
      exact ⟨b',c',Frame.extend g a' b' c' x y (h.ratio hm r),
        y,u,z.trans u.le⟩

theorem Strip.reach (h : Strip f n j) (l : n+2 < j)
    (s : (f (n+1)).value < (f (n+2)).value) : 2^(j-n) ≤ budget n := by
  have left := (h.around le_rfl l s).1
  obtain ⟨F,g,a,b,c⟩ := start_frame n left s
  have follow := h.follow g a b c left s
  obtain ⟨a',b',c',x,y,z⟩ := follow (j-3) (by omega) (by omega)
  have u := (h.around (by omega : n ≤ j-3) (by omega) y).2
  have d := Frame.extend g a' b' c' x y (h.ratio (by omega) (by omega))
  have v := z.trans_lt u
  rw [show j-3+3=j by omega] at d v
  exact duration l g a b c d left s v (h.ok _ le_rfl (by omega)) (h.ok _ (by omega) (by omega))
    (h.ok _ (by omega) (by omega)) (h.ok _ (by omega) le_rfl)

end Projective251
#print axioms Projective251.Strip.weak
#print axioms Projective251.Strip.ratio
#print axioms Projective251.Strip.around
#print axioms Projective251.Strip.follow
#print axioms Projective251.Strip.reach
