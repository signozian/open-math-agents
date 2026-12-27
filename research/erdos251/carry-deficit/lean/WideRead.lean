import SixWidths

/-!
The observed symbol is an integer computed from consecutive
prime gaps alone. Its parity is stable at any visit, and rational
alignment gives the exact even value.
-/
noncomputable section
namespace Carry251
open Remote251

def digits (Q m i : ℕ) := m * word i (size Q)
def symbol (Q m i : ℕ) := read (digits Q m i) (radix Q)

theorem radix_pos (Q : ℕ) : 0 < radix Q := by unfold radix; positivity

variable {Q a t i : ℕ}

theorem Scale.close (h : Scale Q a) (u : t ≤ 4*2^Q) (b : i ≤ 16*Q) :
    |(digits Q (a*t) i:ℝ)/radix Q-((a*t:ℕ):ℝ)*G i| < 1/12 := by
  let k := size Q
  let m := a*t
  have v : 0 < (2:ℝ)^k := by positivity
  have z : (word i k:ℝ)/2^k-G i = -G (i+k)/2^k := by
    field_simp
    linarith only [block_identity i k]
  change |((m * word i k:ℕ):ℝ)/((2^k:ℕ):ℝ)-(m:ℝ)*G i| < 1/12
  push_cast
  rw [mul_div_assoc,← mul_sub,z,← mul_div_assoc,abs_div,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_neg,abs_of_nonneg (G_nonneg _),abs_of_pos v,
    div_lt_iff₀ v]
  have r : 12*(m:ℝ)*(57600*(Q:ℝ)^2)<2^k := by
    exact_mod_cast h.safe u
  have w := mul_le_mul_of_nonneg_left (terminal_small h.large b)
    (by positivity : 0 ≤ (m:ℝ))
  change (m:ℝ)*G (i+k) < 1/12*2^k
  linarith only [r,w]

theorem read_value {u v : ℕ} (p : 0 < v) {k : ℤ}
    (a : |(u:ℝ)/v-k| < 1/12) : (read u v:ℤ)=2*k := by
  have w := read_margin u v p
  have g : |(((read u v:ℤ)-2*k:ℤ):ℝ)| < 1 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [abs_lt.mp a,abs_le.mp w]
  exact sub_eq_zero.mp (Info251.cast_zero g)

theorem Scale.odd (h : Scale Q a) (u : t ≤ 4*2^Q) (b : i ≤ 16*Q)
    (v : Away ((t:ℝ)*(2^i*(a*classicalTotal)))) :
    Odd (symbol Q (a*t) i) := by
  apply read_odd (radix_pos Q) (h.close u b)
  intro k
  rw [shift_real,sub_sub]
  have x : (2:ℝ)^i * (((a*t:ℕ):ℝ)*classicalTotal) =
      (t:ℝ)*(2^i*(a*classicalTotal)) := by push_cast; ring
  rw [x]
  simpa only [Int.cast_add] using v (integerPart (a*t) i+k)

theorem Scale.grid (h : Scale Q a) (u : t ≤ 4*2^Q) (b : i ≤ 16*Q)
    {z : ℤ} (e : ((a*t:ℕ):ℝ)*classicalTotal=z) :
    (symbol Q (a*t) i:ℤ) = 2*((2:ℤ)^i*z-integerPart (a*t) i) := by
  apply read_value (radix_pos Q)
  have g := h.close u b
  rw [shift_real,e] at g
  push_cast at g ⊢
  exact g

end Carry251
#print axioms Carry251.radix_pos
#print axioms Carry251.Scale.close
#print axioms Carry251.read_value
#print axioms Carry251.Scale.odd
#print axioms Carry251.Scale.grid
