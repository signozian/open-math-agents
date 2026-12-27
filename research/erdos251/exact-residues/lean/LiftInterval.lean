import MeshTransfer

/-!
One covered interval of length one supplies the full set of odd
residues. These counts refer to exact integers before reduction.
-/
noncomputable section
namespace Peak251
open Finset
open Classical

theorem lifted (a : ℝ) {z : ℤ} {n : ℕ} (o : Odd z) (p : 0 < n) :
    ∃ v : ℤ, Odd v ∧ (2:ℤ)^n ∣ z-v ∧ scaled v n ∈ Set.Icc a (a+1) := by
  let u := ⌊scaled z n-a⌋
  have low : (u:ℝ) ≤ scaled z n-a := Int.floor_le _
  have high : scaled z n-a < (u:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨z-2^n*u,terminal_odd o _ p,⟨u,by ring⟩,?_⟩
  rw [residual z u 0 n,zero_add,pow_zero,one_mul]
  exact ⟨by linarith only [low],by linarith only [high]⟩

theorem Cover.all_odd {α : Type*} {F : Finset α} {P : α → ℤ} {n t : ℕ}
    {a : ℝ} {I : Set ℝ} (h : Cover F P n t I)
    (l : Set.Icc a (a+1) ⊆ I) (p : 0 < n) (z : ℤ) (o : Odd z) :
    t ≤ (fiber F P n z).card := by
  obtain ⟨v,ov,d,b⟩ := lifted a o p
  refine (h v ov (l b)).trans (card_le_card ?_)
  intro x hx
  obtain ⟨f,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨f,by rwa [e]⟩

theorem exact_odd_run {α : Type*} {F : Finset α} {P : α → ℤ} {n t : ℕ}
    {a : ℝ} {I : Set ℝ} (h : Cover F P n t I)
    (l : Set.Icc a (a+2) ⊆ I) (p : 0 < n) :
    ∃ v : ℤ, Odd v ∧ ∀ j : ℕ, 2*j ≤ 2^n →
      t ≤ (F.filter (fun x => P x = v+2*j)).card := by
  obtain ⟨v,ov,_,b⟩ := lifted a (by decide : Odd (1:ℤ)) p
  refine ⟨v,ov,?_⟩
  intro j hj
  have ev : Even (2*(j:ℤ)) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
  apply h _ (Int.odd_add.mpr (iff_of_true ov ev))
  apply l
  have eq : scaled (v+2*j) n = scaled v n + (2:ℝ)*j/2^n := by
    unfold scaled
    push_cast
    rw [add_div]
  have v₁ : (2:ℝ)*j/2^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hj
  rw [eq]
  exact ⟨b.1.trans (le_add_of_nonneg_right (by positivity)),by linarith only [b.2,v₁]⟩

end Peak251
#print axioms Peak251.lifted
#print axioms Peak251.Cover.all_odd
#print axioms Peak251.exact_odd_run
