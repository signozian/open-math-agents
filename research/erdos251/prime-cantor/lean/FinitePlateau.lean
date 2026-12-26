import PlateauCode

/-!
The final budget uses only a finite prefix of the primes. The symbols
k and r give one less than the number of states and the extra reach.
-/
noncomputable section
namespace Exit251
open Remote251

def lastRank (n k r : ℕ) := n+(k+1+r)
def allowance (B j : ℕ) : ℕ → ℝ
  | 0 => (B:ℝ)*Semi251.cap j
  | l+1 => ((g j:ℝ) + allowance B (j+1) l) / B

def budget (B n k r l : ℕ) : ℝ :=
  (p (lastRank n k r):ℝ) - p n + allowance B (lastRank n k r) l / (B:ℝ)^r

theorem last_le {q : ℕ → ℕ} {B j l : ℕ} (hq : Valid q) (hb : 2 ≤ B)
    (flat : Flat q B j l) : carry q B j ≤ allowance B j l := by
  induction l generalizing j with
  | zero => exact (carry_bound hq hb j).2
  | succ l ih =>
    have h := ih (flat.cut 1 l (by omega))
    have start : q j = B := by simpa using flat 0 (by omega)
    rw [carry_step hq start] at h
    rw [allowance,le_div_iff₀ (by exact_mod_cast (show 0 < B by omega) : (0:ℝ) < B)]
    linarith only [h]

theorem finite_code {q : ℕ → ℕ} {B d n k r l : ℕ}
    (hq : Valid q) (hb : 2 ≤ B) (hd : 0 < d) (hint : Integral q d)
    (flat : Flat q B n (k+1+r+(l+1)))
    (room : (p (n+(k+1+r+(l+1))):ℝ) < (B:ℝ)^l) :
    Fits B d n k (budget B n k r l) := by
  apply fits_of_integral hq hb hd hint r _ (flat.initial _ (by omega))
  · exact fun i hi => reserve hq hb l flat room i (by omega)
  · have more := flat.cut (k+1+r) l (by omega)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (last_le hq hb more)
      (by positivity))

def Fails (q : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ B n k r l : ℕ, 2 ≤ B ∧ Flat q B n (k+1+r+(l+1)) ∧
    (p (n+(k+1+r+(l+1))):ℝ) < (B:ℝ)^l ∧
    ¬ Fits B d n k (budget B n k r l)

theorem irrational {q : ℕ → ℕ} (hq : Valid q)
    (witness : ∀ d, 0 < d → Fails q d) : Irrational (tail q 0) := by
  by_contra rat
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
  have int : Integral q x.den := by
    refine ⟨x.num,?_⟩
    have pos : 0 < (x.den:ℝ) := by exact_mod_cast x.den_pos
    rw [hx,Rat.cast_def]
    field_simp
  obtain ⟨B,n,k,r,l,hb,flat,room,bad⟩ := witness x.den x.den_pos
  exact bad (finite_code hq hb x.den_pos int flat room)

theorem pinned (witness : ∀ d, 0 < d → Fails (fun _ => 2) d) :
    type_of% @Erdos251.erdos_251 := by
  have h := irrational (q := fun _ => 2) (fun _ => le_rfl) witness
  rw [constant_two,classicalTotal_eq] at h
  change Irrational total
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast h)

end Exit251
#print axioms Exit251.finite_code
#print axioms Exit251.irrational
#print axioms Exit251.pinned
