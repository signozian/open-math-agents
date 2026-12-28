import ReciprocalSaw

/-!
At zero phase one can recover a preceding argument using an
integer correction. Half the partial quotient makes a low energy
and a zero correction makes a high energy.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def residue (a : ℝ) (n : ℕ) := offset a (point a 0 n)
def restore (j : ℕ) (b : ℝ) (n d : ℕ) := j*n + turn b 0 n + d

def PairFits (a : ℝ) (h l : ℕ) : Prop :=
  -a/2 ≤ residue a h ∧ residue a h ≤ 0 ∧
    0 ≤ residue a l ∧ residue a l ≤ 1/2

variable {a b : ℝ} {n j : ℕ}

theorem level_zero (p : UnitStep a) : level a 0 = 0 := by
  rw [level,Int.floor_eq_iff]
  push_cast
  constructor <;> linarith only [p.1,p.2]

theorem start_values (p : UnitStep a) : offset a 0 = 0 ∧ moved a 0 = 0 := by
  simp [offset,moved,level_zero p]

theorem residue_eval (p : UnitStep a) (n : ℕ) :
    residue a n = (n:ℝ)*a-turn a 0 n := by
  rw [residue,turn_real p,(start_values p).1,zero_add]

theorem residue_zero (p : UnitStep a) : residue a 0 = 0 := by
  simp [residue,point,(start_values p).1]

theorem turn_exact (p : UnitStep a) (k : ℕ)
    (l : -a/2 ≤ n*a-k) (h : (n:ℝ)*a-k < 1-a/2) :
    turn a 0 n = k ∧ residue a n = n*a-k := by
  have e : level a (point a 0 n) = k := by
    rw [level,Int.floor_eq_iff,point]
    push_cast
    constructor <;> linarith
  have w : turn a 0 n = k := by rw [turn,e,level_zero p,sub_zero,Int.toNat_natCast]
  rw [residue_eval p,w]
  exact ⟨rfl,rfl⟩

theorem restore_eq (p : UnitStep a) (q : UnitStep b) (e : 1/a=j+b) (n d : ℕ) :
    (restore j b n d:ℝ)*a-n = a*(d-residue b n) := by
  have h : 1 = a*(j+b) := by rw [← e,mul_one_div,div_self p.1.ne']
  rw [restore,residue_eval q]
  push_cast
  linarith only [congrArg (fun x : ℝ => (n:ℝ)*x) h]

end Principal251
#print axioms Principal251.level_zero
#print axioms Principal251.start_values
#print axioms Principal251.residue_eval
#print axioms Principal251.residue_zero
#print axioms Principal251.turn_exact
#print axioms Principal251.restore_eq
