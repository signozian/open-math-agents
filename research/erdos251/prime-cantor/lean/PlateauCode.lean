import IntegralBlock
import ShortSpan

/-!
The finite objects counted in the upper sieve. A free initial residue
and nonnegative quotients suffice to specify every offset in the block.
-/
noncomputable section
namespace Exit251
open Remote251 Finset

def Fits (B d n k : ℕ) (H : ℝ) : Prop :=
  ∃ r < d, ∃ z : ℕ → ℕ,
    (∀ i < k, z (i+1) + g (n+i) = B*z i + B*phase B d r i/d) ∧
    ((B:ℝ)-1) * (∑ i ∈ range (k+1), (z i:ℝ)) ≤ H

variable {q : ℕ → ℕ} {B n k d : ℕ}

theorem fits_of_integral (hq : Valid q) (hb : 2 ≤ B) (hd : 0 < d)
    (hint : Integral q d) (r : ℕ) (H : ℝ)
    (flat : Flat q B n (k+1+r))
    (pos : ∀ i ≤ k, 0 < carry q B (n+i))
    (span : (p (n+(k+1+r)):ℝ) - p n +
       carry q B (n+(k+1+r))/(B:ℝ)^r ≤ H) :
    Fits B d n k H := by
  obtain ⟨y,eq,run⟩ := to_states hq hint (flat.initial k (by omega)) pos
  refine ⟨y 0 % d,Nat.mod_lt _ hd,fun i => y i/d,run.read hd,?_⟩
  have hp : 0 ≤ carry q B n := by simpa using (pos 0 (Nat.zero_le _)).le
  have hv : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  exact (mul_le_mul_of_nonneg_left (paid_once eq hd) (sub_nonneg.mpr hv)).trans
    ((short_budget hq hb r flat hp).trans span)

theorem gap_unique {z : ℕ → ℕ} {a m r : ℕ}
    (s : ∀ i < k, z (i+1) + g (n+i) = B*z i + B*phase B d r i/d)
    (t : ∀ i < k, z (i+1) + g (m+i) = B*z i + B*phase B d r i/d)
    (ha : a ≤ k) :
    p (n+a) - p n = p (m+a) - p m := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e := Nat.add_left_cancel ((s a ha).trans (t a ha).symm)
    have y := ih (by omega)
    unfold g at e
    have inc := p_strictMono.monotone
    have pn := inc (show n ≤ n+a by omega)
    have pm := inc (show m ≤ m+a by omega)
    have fn := inc (show n+a ≤ n+a+1 by omega)
    have fm := inc (show m+a ≤ m+a+1 by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc]
    omega

theorem fits_checked (hq : Valid q) (hb : 2 ≤ B) (hd : 0 < d)
    (hint : Integral q d) (r l : ℕ) (H : ℝ)
    (flat : Flat q B n (k+1+r+(l+1)))
    (room : (p (n+(k+1+r+(l+1))):ℝ) < (B:ℝ)^l)
    (span : (p (n+(k+1+r)):ℝ) - p n +
       (B:ℝ)*Semi251.cap (n+(k+1+r))/(B:ℝ)^r ≤ H) :
    Fits B d n k H := by
  apply fits_of_integral hq hb hd hint r H (flat.initial _ (by omega))
  · exact fun i hi => reserve hq hb l flat room i (by omega)
  · exact (add_le_add le_rfl (div_le_div_of_nonneg_right (carry_bound hq hb _).2
      (by positivity))).trans span

end Exit251
#print axioms Exit251.fits_of_integral
#print axioms Exit251.gap_unique
#print axioms Exit251.fits_checked
