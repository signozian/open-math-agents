import WordMean
import WeightedRows

/-!
Several choices of candidate sites may give the same translation.
Estimate the event under a joint tilt, discard rows with extra hits,
and project onto the translation before using its second moment.
-/
noncomputable section
namespace Density251
open Finset Window251 Remote251
variable {Ω V : Type*} [Fintype Ω] [DecidableEq V]

def Occurrence (z H b r h : ℕ) : Prop :=
  ∃ n : ℕ, z < p n ∧ p (n+b+r) ≤ z+H ∧
    word n b % 2^b = h*2^(b-r) ∧ (∀ i < r, 2^b ∣ g (n+b+i)) ∧
    2^b ∣ word (n+r) b

theorem realize (y : ℕ → ℕ) (n a z H m b r h : ℕ)
    (depth : m*r < b) (hh : h < 2^r)
    (col : Coloured y n m b r h a)
    (inside : ∀ j, n ≤ j → j < n+before y m → z < p j ∧ p j ≤ z+H)
    (hit : b+largest y m+m*(m*r) < before y m) :
    Occurrence z H b r h := by
  obtain ⟨e,le,lt,⟨eb,eq⟩,gaps,zero⟩ := fixed_word y n m b r h a col depth hh hit
  refine ⟨e-b,(inside _ (by omega) (by omega)).1,(inside _ (by omega) (by omega)).2,eq,?_,?_⟩
  · rw [Nat.sub_add_cancel eb]
    exact gaps
  · rw [show e-b+r = e+r-b by omega]
    exact zero

theorem project (π : Ω → V) (A : Finset Ω) (B : Finset V) (w : Ω → ℝ)
    (good : ∀ i ∈ A, π i ∈ B) (nn : ∀ i, 0 ≤ w i) :
    (∑ i ∈ A, w i) ≤ ∑ v ∈ B, ∑ i ∈ univ.filter (fun i => π i = v), w i := by
  rw [← sum_fiberwise_of_maps_to (g := π) good w]
  exact sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (subset_univ A)) (fun i _ _ => nn i)

theorem total_square (w : Ω → ℝ) (y : Ω → ℕ → ℕ) (m : ℕ) (v : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (second : (∑ i, w i * ∑ j ∈ range m, (y i j:ℝ)^2) ≤ v^2) :
    (∑ i, w i * (before (y i) m:ℝ)^2) ≤ m*v^2 := by
  have step (i : Ω) :
      w i * (before (y i) m:ℝ)^2 ≤ (m:ℝ) * (w i * ∑ j ∈ range m, (y i j:ℝ)^2) := by
    have bound := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ)) (fun j => (y i j:ℝ))
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at bound
    rw [before,Nat.cast_sum,mul_left_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_left bound (hw i)
  refine (sum_le_sum (s := univ) fun i _ => step i).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left second (Nat.cast_nonneg _)

theorem coded_mass (π : Ω → V) (origin : V → ℕ) (B : Finset V)
    (H m b r h : ℕ) (w : Ω → ℝ) (y : Ω → ℕ → ℕ) (n a : Ω → ℕ)
    (dirty : Ω → Prop) [DecidablePred dirty]
    (v x δ ε : ℝ) (hv : 0 < v) (hx : 0 < x) (hm : 0 < m)
    (depth : m*r < b) (hh : h < 2^r)
    (sound : ∀ i, ¬dirty i → Coloured (y i) (n i) m b r h (a i) ∧
      ∀ j, n i ≤ j → j < n i+before (y i) m →
        origin (π i) < p j ∧ p j ≤ origin (π i)+H)
    (keep : ∀ u, Occurrence (origin u) H b r h → u ∈ B)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (second : (∑ i, w i * ∑ j ∈ range m, (y i j:ℝ)^2) ≤ v^2)
    (mean : x+(b+m*(m*r) : ℕ)+v ≤ ∑ i, w i*(before (y i) m:ℝ))
    (cost : (∑ i ∈ univ.filter dirty, w i) ≤ ε)
    (margin : (δ+ε)*((m:ℝ)*v^2) ≤ x^2) :
    δ ≤ ∑ u ∈ B, ∑ i ∈ univ.filter (fun i => π i = u), w i := by
  let y0 (i : Ω) := (before (y i) m:ℝ)
  let loss (i : Ω) := ((b+m*(m*r):ℕ):ℝ) + largest (y i) m
  have spread : x ≤ ∑ i, w i * (y0 i-loss i) := by
    have maxBound := max_mean w y m v hw mass hv second
    unfold y0 loss
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    rw [← sum_mul,mass,one_mul]
    linarith
  have many : δ+ε ≤ ∑ i ∈ univ.filter (fun i => loss i < y0 i), w i :=
    le_of_mul_le_mul_right (margin.trans (success_mass w y0 loss x _ hx hw
      (fun i => by unfold loss; positivity) spread (total_square w y m v hw second))) (by positivity)
  have clean := remove_extra w _ dirty hw _ ε many cost
  rw [add_sub_cancel_right] at clean
  apply clean.trans
  refine project π _ B w ?_ hw
  intro i hi
  obtain ⟨_,hit,out⟩ := mem_filter.mp hi
  obtain ⟨col,here⟩ := sound i out
  apply keep
  apply realize _ _ _ _ _ _ _ _ _ depth hh col here
  have lift : b+m*(m*r)+largest (y i) m < before (y i) m := by
    unfold y0 loss at hit
    exact_mod_cast hit
  omega

theorem frequency [Fintype V] (π : Ω → V) (B : Finset V) (w : Ω → ℝ)
    (δ R : ℝ) (hd : 0 ≤ δ)
    (many : δ ≤ ∑ u ∈ B, ∑ i ∈ univ.filter (fun i => π i = u), w i)
    (cost : (∑ u : V, ((Fintype.card V:ℝ) *
      ∑ i ∈ univ.filter (fun i => π i = u), w i)^2) ≤ R * Fintype.card V) :
    δ^2 * Fintype.card V ≤ B.card * R := by
  apply unweight B _ R δ hd _ cost
  rw [← mul_sum, mul_comm δ]
  exact mul_le_mul_of_nonneg_left many (Nat.cast_nonneg _)

end Density251
#print axioms Density251.realize
#print axioms Density251.coded_mass
#print axioms Density251.frequency
