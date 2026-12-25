import Mathlib.Tactic

/-!
The deterministic part of the comparison sequence. The terminal
height specifies the parity and the independent input chooses the
pair of possible positive gaps.
-/
namespace Phase251
namespace Model

def previous (h w : ℕ) := h/2 + 1 + w
def emit (h w : ℕ) := 2*(1+w) - h%2

theorem step (h w : ℕ) :
    0 < emit h w ∧ 2 * previous h w = h + emit h w := by
  unfold previous emit
  omega

theorem recover (h g w : ℕ) (hg : 0 < g) :
    emit h w = g ↔ w = (g-1)/2 ∧ (g+h)%2=0 := by
  unfold emit
  omega

def code (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 * code a k + a k

theorem block (H a : ℕ → ℕ) (k : ℕ)
    (ok : ∀ i < k, 2*H i = H (i+1) + a i) :
    2^k * H 0 = H k + code a k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    rw [code,pow_succ',mul_assoc,ih (fun i hi => ok _ (by omega)),mul_add,ok k (by omega)]
    omega

theorem terminal_residue (H a : ℕ → ℕ) (k : ℕ)
    (ok : ∀ i < k, 2*H i = H (i+1) + a i) :
    2^k ∣ H k + code a k := by
  rw [← block H a k ok]
  exact dvd_mul_right _ _

theorem extend_left (a : ℕ → ℕ) (k y : ℕ)
    (ok : 2^k ∣ y + code a k) :
    ∃ H : ℕ → ℕ, H k = y ∧ ∀ i < k, 2*H i = H (i+1) + a i := by
  induction k generalizing y with
  | zero => exact ⟨fun _ => y,rfl,fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ok
    rw [code,pow_succ',mul_assoc] at hw
    have e : (y+a k)/2 + code a k = 2^k*w := by omega
    obtain ⟨H,hy,stepH⟩ := ih ((y+a k)/2) ⟨w,e⟩
    refine ⟨fun i => if i = k+1 then y else H i, by simp,?_⟩
    intro i hi
    by_cases h : i=k
    · subst i
      simp [hy]
      omega
    · simp only [if_neg (show i ≠ k+1 by omega), if_neg (show i+1 ≠ k+1 by omega)]
      exact stepH i (by omega)

theorem unique_input (H a w : ℕ → ℕ) (k : ℕ)
    (pos : ∀ i < k, 0 < a i)
    (ok : ∀ i < k, 2*H i = H (i+1) + a i) :
    (∀ i < k, emit (H (i+1)) (w i) = a i) ↔
      ∀ i < k, w i = (a i - 1)/2 := by
  constructor
  · exact fun h i hi => ((recover _ _ _ (pos i hi)).mp (h i hi)).1
  · intro h i hi
    apply (recover _ _ _ (pos i hi)).mpr
    exact ⟨h i hi,by have := ok i hi; omega⟩

end Model
end Phase251
#print axioms Phase251.Model.terminal_residue
#print axioms Phase251.Model.extend_left
#print axioms Phase251.Model.unique_input
