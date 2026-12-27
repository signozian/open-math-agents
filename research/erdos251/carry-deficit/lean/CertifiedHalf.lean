import BalancedTotal

/-!
One common interval for all bases through 2^1000. In that
interval the observed count divided by the exact integer upper
bound differs from one half by less than one part in two billion.
-/
noncomputable section
namespace Carry251

theorem half_ratio {A B : ℝ} (p : 0 < B) (g : 1000000000*|2*A-B| < B) :
    |A/B - 1/2| < 1/2000000000 := by
  have t : -B < 1000000000*(2*A-B) ∧ 1000000000*(2*A-B)<B := by
    rw [← abs_lt,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1000000000)]
    exact g
  rw [show A/B - 1/2=(2*A-B)/(2*B) by field_simp,
    abs_lt,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [t.1,t.2]

set_option exponentiation.threshold 4096 in
theorem certified_half (Q : ℕ) (l : 3000000000000000 ≤ Q)
    (u : Q ≤ 16000000000000000) :
    ∃ r : ℕ, Window Q r ∧ 0 < baseline Q r ∧
       ∀ a : ℕ, 0 < a → a ≤ 2^1000 →
         |(observed Q a r:ℝ)/baseline Q r - 1/2| < 1/2000000000 := by
  obtain ⟨r,w,t⟩ := common_window Q l u
  have p := base_positive (by omega : 0 < Q) r
  have z : 1000 ≤ 3*Q := by omega
  refine ⟨r,w,p,?_⟩
  intro a y b
  have g : Scale Q a := ⟨by omega,y,b.trans (Nat.pow_le_pow_right (by decide) z)⟩
  exact half_ratio (by exact_mod_cast p) ((t a y b).within g w l u)

end Carry251
#print axioms Carry251.half_ratio
#print axioms Carry251.certified_half
