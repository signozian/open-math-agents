import RowCover

/-!
Apply the arithmetic survey directly at the true origin. This
gives an all-mask support bound, including the empty mask, on
each tested scale without an exceptional set.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t m : ℕ} {A : Finset ℕ}

theorem precise_hit (h : 64 ≤ t) (p : 2^(250*t) ≤ m) (u : m < 2^(251*t))
    (s : A ⊆ range (251*t)) (v : Hit (251*t) m A) :
    (2:ℝ)^(501*t)*|classicalTotal-back (251*t) (node (251*t) A (251*t))| ≤ 1 := by
  let y := node (251*t) A (251*t)
  have a := abs_sub_le (T (251*t)) (reference (251*t)) y
  rw [abs_sub_comm (reference (251*t)) y] at a
  have z := mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^(250*t))
  have f : (2:ℝ)^(250*t)*|y-reference (251*t)| ≤ 1/8 := visible p u s v
  rw [show 501*t=250*t+251*t by omega,pow_add,mul_assoc,
    ← abs_of_pos (by positivity : (0:ℝ)<2^(251*t)),← abs_mul,back_difference]
  change (2:ℝ)^(250*t)*|T (251*t)-y| ≤ 1
  linarith only [f,z,unshifted h]

theorem Survey.excludes (g : Survey) (h : 64 ≤ t) (l : t ≤ 20971520)
    (p : 2^(250*t) ≤ m) (u : m < 2^(251*t))
    (s : A ⊆ range (251*t)) (v : Hit (251*t) m A) :
    2^(57*t) < first (251*t) A := by
  obtain ⟨j,a,b,c,y⟩ := g.row h l
  by_contra! w
  have r := y.excludes c h a b (first_pos _ _) w
    (back_clear (n:=251*t) (node_first _ _ (251*t)))
  exact r.not_ge (precise_hit h p u s v)

theorem Survey.few (g : Survey) (h : 64 ≤ t) (l : t ≤ 20971520) : Few t := by
  intro L U p e u v
  have a : allHits (251*t) L U ⊆ support (251*t) L U (awayMasks (251*t) (57*t)) := by
    intro m hm
    obtain ⟨i,j,A,s,x⟩ := support_iff.mp hm
    have b := g.excludes h l (p.trans i) (j.trans_lt u) (mem_powerset.mp s) x
    exact support_iff.mpr ⟨i,j,A,mem_filter.mpr ⟨s,b⟩,x⟩
  exact (card_le_card a).trans (ratio_support (lt_of_lt_of_le (by positivity) p) e u v)

theorem Survey.full_gap (g : Survey) (h : 64 ≤ t) (l : t ≤ 20971520) : BandGap t := by
  have a := in_band h le_rfl (ordered t)
  have b := in_band h (ordered t) le_rfl
  let U := stopAt t-1
  have m : start t ≤ U := by
    have p : 0 < 2^(250*t) := by positivity
    unfold U stopAt
    omega
  have k : U ≤ stopAt t := Nat.sub_le _ _
  have r := g.few h l (start t) U (a.large h) m (k.trans_lt (b.small h)) (k.trans (a.ratio h b))
  have z : U+1=stopAt t := by
    have p : 0 < 2^(250*t) := by positivity
    unfold U stopAt
    omega
  have e : start t+2^(195*t)*2^(55*t) ≤ U+1 := by rw [block_length t,z,stopAt]
  obtain ⟨x,v,y,q⟩ := get_run (by positivity) (r.trans_lt (affordable h)) e
  rw [z] at y
  exact ⟨x,⟨v,y⟩,q⟩

theorem Survey.full_record (g : Survey) (h : 64 ≤ t) (l : t ≤ 20971520) :
    recordGap t = cutoff t :=
  (record_bound t).antisymm (record_lower le_rfl
    (Or.inl (gap_less (cutoff_below t) (gap_meets (g.full_gap h l)))))

end Interval251
#print axioms Interval251.precise_hit
#print axioms Interval251.Survey.excludes
#print axioms Interval251.Survey.few
#print axioms Interval251.Survey.full_gap
#print axioms Interval251.Survey.full_record
