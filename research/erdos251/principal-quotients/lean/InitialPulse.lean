import RunControl

/-!
At the initial pair the first error has modulus one. Thus the
allowed input length is the actual length of the rotation segment.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def startBasis (a : ℕ) : Basis := ((1,0),(a,1))

theorem start_regular (a : ℕ) : Regular (startBasis a) := by
  simp [startBasis,Regular,Unity]

variable {C D M w i a : ℕ} {V : Basis} {x : ℝ}

theorem start_angle (p : Straddle x (startBasis a).1 (startBasis a).2) :
    angle x (startBasis a) = x-a := by
  have h := p.1
  simp only [err,startBasis,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,
    zero_sub,neg_mul] at h
  simp only [angle,err,startBasis,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,
    zero_sub,abs_neg,abs_one,div_one]
  exact abs_of_pos (by linarith only [h])

theorem start_pulse (p : Straddle x (startBasis a).1 (startBasis a).2)
    (t : ℝ) (M : ℕ) : pulse (angle x (startBasis a)) t M = pulse x t M := by
  rw [start_angle p]
  apply sum_congr rfl
  intro k _
  have e : point (x-a) t (k+1) = point x t (k+1)-(((k+1)*a:ℕ):ℤ) := by
    unfold point
    push_cast
    ring
  rw [e,saw_sub]

theorem Run.pulse_limit (h : Run C D (startBasis a) V 0 w i)
    (g : Straddle x V.1 V.2) (l : 0 < M) (s : M < V.2.2) (t : ℝ) :
    |pulse x t M|+1 ≤ 4*(allowance D M:ℝ) := by
  have p := h.back (start_regular a) g
  have f : Fits x M (startBasis a) M := by
    have y : angle x (startBasis a) < 1 := p.unit.2
    rw [Fits,show |err x (startBasis a).1|=1 by simp [err,startBasis],mul_one]
    linarith only [y]
  have c := h.control (start_regular a) g l (Or.inl s) t M f
  rw [start_pulse p,Nat.cast_zero,add_zero,
    show allowance (4*D) M = 4*(allowance D M) by unfold allowance;ring] at c
  push_cast at c
  exact c

end Principal251
#print axioms Principal251.start_regular
#print axioms Principal251.start_angle
#print axioms Principal251.start_pulse
#print axioms Principal251.Run.pulse_limit
