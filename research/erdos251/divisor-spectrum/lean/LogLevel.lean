import Density

/-!
Arbitrarily small fixed multiples of the past width in excess of the
critical rank suffice for a criterion with a logarithmic saving. The
density input is separate from the open arithmetic upper bound.
-/

noncomputable section
namespace Spectrum251
open Filter

def Saving : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ B : ℕ, ∃ j a m : ℕ, B ≤ j ∧ B ≤ m ∧
    compatible r j a m ∧ statistic j a m ≤ 1/(2:ℝ)^m

theorem saving_pinned (supply : Abundant) (gain : Saving) :
    type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨r,rp,small⟩ := gain
  obtain ⟨c,cp,many⟩ := supply r rp
  obtain ⟨L,hl⟩ := eventually_atTop.1 ((Advantage251.scheduled_integral fail).and many)
  obtain ⟨M,hm⟩ := exists_nat_gt (8/c)
  obtain ⟨j,a,m,hj,big,ok,miss⟩ := small (max 16 (max M L))
  obtain ⟨int,ab⟩ := hl j (by omega)
  have size : 8 ≤ c*m := by
    have le : (M:ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
    rw [mul_comm,← div_le_iff₀ cp]
    exact hm.le.trans le
  exact (not_lt_of_ge miss) (signal r j a m c rp cp (by omega) ok int ab size)

def scale (r j : ℕ) := j/(r*j.log2)
def extra (r j : ℕ) := j.log2/r

theorem trunc (x b : ℕ) (bp : 0 < b) (le : b ≤ x) :
    x ≤ 2*b*(x/b) := by
  have pos := Nat.div_pos le bp
  have ab := Nat.mod_add_div x b
  have rem := Nat.mod_lt x bp
  have low := Nat.le_mul_of_pos_right b pos
  rw [mul_assoc]
  omega

theorem schedule (r j : ℕ) (rp : 0 < r)
    (wide : 8 ≤ j.log2) (early : r ≤ j.log2) (fits : r*j.log2 ≤ j) :
    compatible (4*r*r) j (scale r j) (extra r j) := by
  let u := j.log2
  have up : 0 < u := by unfold u; omega
  have bp : 0 < r*u := by positivity
  have bound : 8 ≤ r*u := wide.trans (Nat.le_mul_of_pos_left _ rp)
  have x := trunc j (r*u) bp fits
  have y := trunc u r rp early
  rw [compatible,scale,extra]
  refine ⟨Nat.div_pos fits bp,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ bound).trans (Nat.mul_div_le j _)
  · calc
      j ≤ 2*(r*u)*(j/(r*u)) := x
      _ ≤ 2*(r*(2*r*(u/r)))*(j/(r*u)) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ y))
      _ = 4*r*r*(j/(r*u))*(u/r) := by ring
  · have l := (Nat.div_le_self j.log2 r).trans (Nat.log2_le_self j)
    omega

def LogSaving : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ B : ℕ, ∃ j ≥ B, r*j.log2 ≤ j ∧
    statistic j (scale r j) (extra r j) ≤ 1/(2:ℝ)^(extra r j)

theorem log_to_general (gain : LogSaving) : Saving := by
  obtain ⟨r,rp,test⟩ := gain
  refine ⟨4*r*r,by positivity,?_⟩
  intro B
  let m := 8+r+B*r
  obtain ⟨j,hj,bound,miss⟩ := test (max B (2^m))
  have jp : 0 < j := lt_of_lt_of_le (pow_pos (by decide : 0 < (2:ℕ)) m) (by omega)
  have lo : m ≤ j.log2 := (Nat.le_log2 jp.ne').mpr (by omega)
  unfold m at lo
  exact ⟨j,scale r j,extra r j,by omega,(Nat.le_div_iff_mul_le rp).mpr (by omega),
    schedule r j rp (by omega) (by omega) bound,miss⟩

theorem logarithmic_pinned (supply : Abundant) (gain : LogSaving) :
    type_of% @Erdos251.erdos_251 :=
  saving_pinned supply (log_to_general gain)

#print axioms Spectrum251.saving_pinned
#print axioms Spectrum251.schedule
#print axioms Spectrum251.logarithmic_pinned
end Spectrum251
