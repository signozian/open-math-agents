import UpperPaths
import EarlyPath

/-!
The first two plateaus of the height minimax value. All upper
heights from one through 2^2048 are covered, with the exact
transition checked using the infinite prime sum itself.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

set_option exponentiation.threshold 262144
set_option maxHeartbeats 2400000

theorem sizes : 2^1007 < lateCap ∧ lateCap < 2^1008 ∧ 2^2048 < earlyCap := by
  decide +kernel

theorem after_switch {B : ℕ} (u : lateCap ≤ B) (v : B < earlyCap) :
    Exact B innerPeak :=
  ⟨force_at earlyPath (by decide) v innerPeak_here innerPeak_bounds.2,switched_upper u⟩

theorem exact_height {B : ℕ} (u : 1 ≤ B) (v : B ≤ 2^2048) :
    Exact B (if B < lateCap then peak else innerPeak) := by
  split
  · exact before_switch u (by assumption)
  · exact after_switch (by omega) (v.trans_lt sizes.2.2)

open Principal251

theorem digits_of {n a t : ℕ} (g : n < 65536)
    (f : t*scale n+10^34*(literal+2^38) < 10^34*(a*scale n) ∧
      10^34*(a*scale n) < 10^34*literal+(t+1)*scale n) :
    t < 10^34*((a:ℝ)-phase n) ∧ 10^34*((a:ℝ)-phase n) < t+1 := by
  obtain ⟨p,l,r⟩ := orbit_box g
  have x : (0:ℝ) < scale n := by exact_mod_cast p
  have y : (t:ℝ)*scale n+10^34*(literal+((2^38:ℕ):ℝ)) < 10^34*(a*(scale n:ℝ)) := by
    exact_mod_cast f.1
  have z : 10^34*(a*(scale n:ℝ)) < 10^34*(literal:ℝ)+(t+1:ℝ)*scale n := by
    exact_mod_cast f.2
  constructor <;> apply (mul_lt_mul_iff_right₀ x).mp
  · linarith only [y,r]
  · linarith only [z,l]

theorem digits_first :
    4999989950471019005418497619058760 < 10^34*peak ∧
    10^34*peak < 4999989950471019005418497619058761 := by
  have d := digits_of (n:=57478) (a:=center) (t:=4999989950471019005418497619058760)
    (by decide) (by decide +kernel)
  norm_num at d ⊢
  exact d

theorem digits_second :
    4999951434626879604422674557798022 < 10^34*innerPeak ∧
    10^34*innerPeak < 4999951434626879604422674557798023 := by
  have d := digits_of (n:=34674) (a:=innerCenter) (t:=4999951434626879604422674557798022)
    (by decide) (by decide +kernel)
  norm_num at d ⊢
  exact d

end Parity251
#print axioms Parity251.sizes
#print axioms Parity251.after_switch
#print axioms Parity251.exact_height
#print axioms Parity251.digits_of
#print axioms Parity251.digits_first
#print axioms Parity251.digits_second
