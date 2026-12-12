import Moments
import Predictor

/-!
Prime positions, normalized weighted tails and incidence estimates.
Translation is by X+1+j with j in Fin X. Moving the origin by another
half unit implements intervals open on the left and closed on the right.
-/

noncomputable section
namespace Cell251
open Finset Remote251

def origins (X : ℕ) (_j : Fin X) : ℝ := 1/X
def primes (X h N : ℕ) (hp : 0 < h) (j : Fin X) : Data where
  x i := ((p i:ℝ)-X-j.val-3/2)/h
  u i := G i/h
  size := N
  ok := by
    constructor
    · intro i k ik
      exact div_le_div_of_nonneg_right (by gcongr; exact p_strictMono.monotone ik) (by positivity)
    · intro i
      exact div_nonneg (G_pos i).le (by positivity)
    · intro i
      rw [G_succ,g,Nat.cast_sub (p_strictMono.monotone (Nat.le_succ i))]
      ring

def hit (X h N : ℕ) (hp : 0 < h) (s : Finset ℕ) (j : Fin X) (t : ℕ) :=
  flag ((row (primes X h N hp j) t 1).filter (fun i => i ∈ s))

theorem uniform_mass (X : ℕ) (f : Fin X → ℝ) :
    mass (origins X) f = (∑ j, f j)/X := by
  rw [mass,Finset.sum_div]
  exact sum_congr rfl fun _ _ => by rw [origins,one_div,inv_mul_eq_div]

theorem uniform_unit (X : ℕ) (xp : 0 < X) : ∑ j, origins X j = 1 := by
  simp only [origins,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem occurrence (X h N i t L : ℕ) (hp : 0 < h) :
    (univ.filter (fun j : Fin X => i ∈ row (primes X h N hp j) t L)).card ≤ L*h := by
  let S := univ.filter (fun j : Fin X => i ∈ row (primes X h N hp j) t L)
  change S.card ≤ L*h
  rcases S.eq_empty_or_nonempty with nil|ne
  · simp [nil]
  let a := S.min' ne
  have ha : a ∈ S := S.min'_mem _
  have top := (mem.mp (mem_filter.mp ha).2).2.2
  change ((p i:ℝ)-X-a.val-3/2)/h < (t:ℝ)+L at top
  rw [div_lt_iff₀ (by positivity)] at top
  have into : Set.MapsTo (fun j : Fin X => j.val) (↑S) (↑(Ico a.val (a.val+L*h))) := by
    intro b hb
    have low := (mem.mp (mem_filter.mp hb).2).2.1
    change (t:ℝ) ≤ ((p i:ℝ)-X-b.val-3/2)/h at low
    rw [le_div_iff₀ (by positivity)] at low
    refine mem_Ico.mpr ⟨S.min'_le b hb,?_⟩
    exact_mod_cast (show (b.val:ℝ) < a.val+L*(h:ℝ) by linarith only [low,top])
  have count := card_le_card_of_injOn Fin.val into Fin.val_injective.injOn
  rw [Nat.card_Ico] at count
  omega

theorem sum_positions (X h N t L : ℕ) (hp : 0 < h) (f : ℕ → ℝ) (pos : ∀ i, 0 ≤ f i) :
    (∑ j : Fin X, ∑ i ∈ row (primes X h N hp j) t L, f i) ≤
          ((L:ℝ)*h) * ∑ i ∈ range N, f i := by
  have expand (j : Fin X) (_ : j ∈ univ) :
      ∑ i ∈ row (primes X h N hp j) t L, f i =
        ∑ i ∈ range N, if i ∈ row (primes X h N hp j) t L then f i else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    rw [mem_filter]
    exact ⟨fun h => ⟨mem_range.mpr (mem.mp h).1,h⟩,And.right⟩
  rw [sum_congr rfl expand,sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast occurrence X h N i t L hp) (pos i)

theorem expected_first (X h N t L : ℕ) (xp : 0 < X) (hp : 0 < h)
    (budget : (∑ i ∈ range N, G i) ≤ 10*X) :
    mass (origins X) (fun j => full (primes X h N hp j) t L) ≤ 10*L := by
  have a := sum_positions X h N t L hp G (fun i => (G_pos i).le)
  have b := mul_le_mul_of_nonneg_left budget (show (0:ℝ) ≤ (L:ℝ)*h by positivity)
  have form (j : Fin X) : full (primes X h N hp j) t L =
      (∑ i ∈ row (primes X h N hp j) t L, G i)/(h:ℝ) := by
    rw [full,Finset.sum_div]
    rfl
  simp only [form,uniform_mass,← Finset.sum_div]
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  linarith only [a,b]

theorem hit_bound (X h N t : ℕ) (hp : 0 < h) (s : Finset ℕ) :
    mass (origins X) (fun j => hit X h N hp s j t) ≤ (h:ℝ)*s.card/X := by
  rw [uniform_mass]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have a := sum_positions X h N t 1 hp (fun i => if i ∈ s then 1 else 0)
    (fun i => by split_ifs <;> norm_num)
  simp only [sum_boole,Nat.cast_one,one_mul] at a
  apply le_trans (sum_le_sum (s:=univ) (fun j _ => flag_le
    ((row (primes X h N hp j) t 1).filter (fun i => i ∈ s)))) (a.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast card_le_card (show (range N).filter (fun i => i ∈ s) ⊆ s from
    fun _ hi => (mem_filter.mp hi).2)

theorem finite_budget (X N c : ℕ) (h : Predictor251.span 0 N c ≤ 10*X) :
    (∑ i ∈ range N, G i) ≤ 10*X := by
  simpa only [Nat.zero_add] using (Predictor251.finite_mass 0 N c).trans h

theorem prime_frequency (X h N c : ℕ) (xp : 0 < X) (hp : 0 < h) (s : Finset ℕ)
    (b : Box) (A : ℕ) (ap : 0 < A) (M : ℝ) (mp : 0 < M)
    (budget : Predictor251.span 0 N c ≤ 10*X)
    (tests : Checks (primes X h N hp) (origins X) (hit X h N hp s) M
      200000 (origins X) b 0 A) :
    (X:ℝ) < 10000*M*h*s.card := by
  have pos : ∀ j, 0 ≤ origins X j := fun _ => by unfold origins; positivity
  have root := root_cost (primes X h N hp) (origins X) b A ap pos (uniform_unit X xp)
    (fun j _ => expected_first X h N j b.L xp hp (finite_budget X N c budget))
  obtain ⟨t,large⟩ := finite_transfer _ _ _ _ mp pos (fun _ _ => flag_bounds _) b A root tests
  have out := large.trans_le (hit_bound X h N t hp s)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at out
  linarith only [out]

#print axioms Cell251.occurrence
#print axioms Cell251.expected_first
#print axioms Cell251.prime_frequency
end Cell251
