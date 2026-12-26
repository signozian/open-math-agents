import EditCount
import SparseSeries

/-!
Compare a retained rank with its original prime. A shared future
of r more ranks makes the difference exponentially small.
-/
noncomputable section
namespace Thin251
open Finset Remote251
namespace Schedule

def height (s : Schedule) (i : ℕ) := s.tail i - s.label i

theorem old_le (s : Schedule) (i : ℕ) : T (s.index i) ≤ s.tail i := by
  let a (j : ℕ) := (p (j+s.index i):ℝ)/2/2^j
  have h (j : ℕ) : a j ≤ s.term i j := by
    unfold a term label
    rw [div_div,pow_succ',Nat.add_comm i j]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (p_strictMono.monotone (s.rising.add_le_nat j i))) (by positivity)
  have ha : Summable a := (s.converges i).of_nonneg_of_le
    (fun _ => by unfold a; positivity) h
  rw [T_eq_tsum,tail]
  exact ha.tsum_le_tsum h (s.converges i)

theorem nonneg (s : Schedule) (i : ℕ) : 0 ≤ s.height i := by
  exact sub_nonneg.mpr ((sub_nonneg.mp (G_nonneg (s.index i))).trans (s.old_le i))

theorem jump (s : Schedule) (i : ℕ) :
    s.height i = s.tail (i+1) - s.tail i := by
  rw [height,advance]
  ring

theorem old_step (s : Schedule) (i : ℕ) (h : s.index (i+1) = s.index i + 1) :
    s.tail (i+1) - T (s.index (i+1)) = 2*(s.tail i - T (s.index i)) := by
  rw [h,advance,T,T,pre,pow_succ,label]
  push_cast
  ring

theorem scale (s : Schedule) (i r : ℕ) (clean : missed s.index (i+r) = missed s.index i) :
    s.tail (i+r) - T (s.index (i+r)) = 2^r * (s.tail i - T (s.index i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step : s.index (i+r+1) = s.index (i+r)+1 := by
      have a := intact s.rising clean (r+1) le_rfl
      have b := intact s.rising clean r (Nat.le_succ _)
      exact a.trans (congrArg (fun n : ℕ => n+1) b.symm)
    have prev : missed s.index (i+r) = missed s.index i := by
      have m := missed_mono s.rising
      exact le_antisymm ((m (by omega : i+r ≤ i+r.succ)).trans_eq clean) (m (by omega))
    rw [← Nat.add_assoc,old_step s _ step,ih prev,pow_succ',mul_assoc]

theorem near (s : Schedule) (i r : ℕ) (clean : missed s.index (i+r) = missed s.index i) :
    (2:ℝ)^r * |s.tail i - T (s.index i)| ≤ s.height (i+r) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (s.old_le i)),← scale s i r clean,height]
  exact sub_le_sub_left (sub_nonneg.mp (G_nonneg _)) _

end Schedule
end Thin251
#print axioms Thin251.Schedule.old_le
#print axioms Thin251.Schedule.nonneg
#print axioms Thin251.Schedule.scale
#print axioms Thin251.Schedule.near
