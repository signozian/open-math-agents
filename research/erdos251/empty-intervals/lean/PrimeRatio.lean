import UnionEstimate

/-!
An entirely integral entropy comparison. The ratio 194/251 is
strictly above the entropy threshold and the polynomial factor in
the union estimate remains explicit.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

theorem binomial_point {j n : ℕ} (h : j ≤ n) (a b : ℕ) :
    a^j*b^(n-j)*n.choose j ≤ (a+b)^n := by
  rw [add_pow]
  simp only [Nat.cast_id]
  exact single_le_sum (f:=fun m => a^m*b^(n-m)*n.choose m)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))

theorem ratio_check :
    (251:ℕ)^251 < 57^57*194^194*2^194 := by decide

theorem ratio_threshold (s : ℕ) : Threshold (251*s) (57*s) := by
  refine ⟨by omega,?_⟩
  have c := binomial_point (show 57*s ≤ 251*s by omega) 57 194
  have m := Nat.pow_le_pow_left ratio_check.le s
  rw [show 251*s-57*s=194*s by omega] at c ⊢
  rw [pow_mul,pow_mul,show 57+194=251 by decide,pow_mul] at c
  rw [mul_pow,mul_pow] at m
  rw [pow_mul]
  exact Nat.le_of_mul_le_mul_left (c.trans m) (by positivity)

theorem exact_ratio_cap (s : ℕ) :
    costCap (251*s) (57*s) = (3+5*(57*s+1)*(251*s+1))*2^(194*s) := by
  rw [costCap,show 251*s-57*s=194*s by omega]

theorem ratio_support {s L U : ℕ} (p : 0 < L) (l : L ≤ U)
    (u : U < 2^(251*s)) (v : U ≤ 2*L) :
    (support (251*s) L U (awayMasks (251*s) (57*s))).card ≤
      (3+5*(57*s+1)*(251*s+1))*2^(194*s) := by
  rw [← exact_ratio_cap]
  exact away_count p l u v (ratio_threshold s)

end Interval251
#print axioms Interval251.binomial_point
#print axioms Interval251.ratio_check
#print axioms Interval251.ratio_threshold
#print axioms Interval251.exact_ratio_cap
#print axioms Interval251.ratio_support
