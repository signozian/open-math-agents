import LongRun
import UpperMultiple

/-!
A closed rational exclusion for both conventional normalizations.
Only one unedited, consecutive word is needed. Every prime,
composite and arithmetic comparison is certified in Lean.
-/
noncomputable section
namespace Collision251
open Remote251

def multiplier : ℕ :=
  2724597859621941281268985469621913665458528838678601236617951860994098741555354557406783635961635175444277505795889316077551503938838790486051940041086434552263162522368778103847922444324024388402125775326707707078221265720551305977567297550898348735093997553452324353831965143118500275622835554734450899743872232845538909544374113628347

def upperInteger : ℕ :=
  2724597939431636481577256926975181694562780447368547675285677964727200388869396770850147909778004526032982727841095946570982539614506745274042754901339859023214945470747537242430032398947823377527008730089617836139959712634616213834535225596965883429651771220765173516109339808392589926438043845642532223513390928882205270296561850648373228911295687553700

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
theorem long_occurrence :
    ∃ i : ℕ, InBand i ∧ UpperMultiple i (2^1120) := by
  let i := Nat.count Nat.Prime 1000000029292284271
  have l : p i=1000000029292284271 := Nat.nth_count LongRun.union8.prime
  have s : InBand i := by unfold InBand; rw [l]; norm_num
  have h := (LongRun.union8.result i l).2
  refine ⟨i,s,UpperMultiple.detect (a:=multiplier) (c:=upperInteger)
    (H:=2^63) h (by rw [Nat.cast_pow,Nat.cast_ofNat]; exact endpoint_ceiling s) ?_ ?_⟩ <;> decide

theorem denominator_split {e d : ℕ} {u : ℤ}
    (hd : 0 < d) (eq : classicalTotal=(u:ℝ)/(2^e*(d:ℝ))) :
    16000000000000000 < e ∨ 2^1120 < d := by
  obtain ⟨i,s,m⟩ := long_occurrence
  exact (m.exclude hd eq).imp_left (fun h => lt_of_le_of_lt s.rank.1 h)

theorem conventional_denominator {q : ℚ} (eq : classicalTotal=(q:ℝ)) :
    2^1120 < q.den := by
  have x : classicalTotal=(q.num:ℝ)/(2^0*(q.den:ℝ)) := by
    rw [eq,Rat.cast_def,pow_zero,one_mul]
  exact (denominator_split q.den_pos x).resolve_left (by decide)

theorem pinned_denominator {q : ℚ} (eq : total=(q:ℝ)) :
    2^1120 < q.den := by
  have x : classicalTotal=(q.num:ℝ)/(2^1*(q.den:ℝ)) := by
    rw [classicalTotal_eq,eq,Rat.cast_def,pow_one,div_div,mul_comm (q.den:ℝ)]
  exact (denominator_split q.den_pos x).resolve_left (by decide)

end Collision251
#print axioms Collision251.long_occurrence
#print axioms Collision251.denominator_split
#print axioms Collision251.conventional_denominator
#print axioms Collision251.pinned_denominator
