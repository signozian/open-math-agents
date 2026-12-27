import LocalRecord

/-!
Below-cap observations at two scales whose ratio is at most
eight must use the same rational point. Hence a strict rise from
an unsaturated value forces a complete interval of maximal values.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t u b c : ℕ} {y z : ℝ}

theorem Witness.tiny (a : Witness t b y) (h : 64 ≤ t) :
    (2:ℝ)^(501*t)*|classicalTotal-y| ≤ 1 := by
  obtain ⟨i,l,_,v⟩ := a.near
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 501*t ≤ 501*i))
    (abs_nonneg _)).trans (small_absolute (by omega) v)

theorem Witness.same (a : Witness t b y) (d : Witness u c z)
    (h : 256 ≤ t) (l : t ≤ u) (r : u ≤ 8*(t+3)) : y=z := by
  have k : (4:ℝ)*b*c ≤ 2^(501*t) := by
    have f : (b:ℝ) ≤ 2^(55*t) := by exact_mod_cast a.low.trans (cutoff_below t)
    have g : (c:ℝ) ≤ 2^(55*u) := by exact_mod_cast d.low.trans (cutoff_below u)
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 4))
      g (Nat.cast_nonneg _) (by positivity))
    rw [show (4:ℝ)=2^2 by norm_num,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have v := k.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 501*t ≤ 501*u))
  have x := (mul_le_mul_of_nonneg_right k (abs_nonneg _)).trans (a.tiny (by omega))
  have w := (mul_le_mul_of_nonneg_right v (abs_nonneg _)).trans (d.tiny (by omega))
  have p := abs_sub_le y classicalTotal z
  rw [abs_sub_comm y classicalTotal] at p
  have f := mul_le_mul_of_nonneg_left p (show (0:ℝ) ≤ (b:ℝ)*c by positivity)
  apply cleared_product a.grid d.grid a.pos d.pos
  linarith only [x,w,f]

theorem jump_law (h : 256 ≤ t) (a : recordGap t < cutoff t)
    (v : recordGap t < recordGap (t+1)) (l : t+3 ≤ u) (r : u ≤ 8*(t+3)) :
    recordGap u = cutoff u := by
  by_contra b
  obtain ⟨i,y,f⟩ := witness_exists (by omega) a
  obtain ⟨j,z,g⟩ := witness_exists (by omega) ((record_bound u).lt_of_ne b)
  have e := f.same g h (by omega) r
  obtain ⟨k,x,_,q⟩ := g.near
  have c : clears i z := e ▸ f.grid
  have w : i ≤ recordGap (t+1) := f.price.trans v
  rcases record_spec (t+1) with s|s
  · exact (gap_avoids (by omega) s f.pos w c).not_ge (from_later (by omega) (by omega) q)
  · exact (gap_avoids (by omega) s f.pos w c).not_ge (from_later (by omega) (by omega) q)

end Interval251
#print axioms Interval251.Witness.tiny
#print axioms Interval251.Witness.same
#print axioms Interval251.jump_law
