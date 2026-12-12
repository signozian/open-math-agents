import FormalConjectures.ErdosProblems.«251»

/-!
Two possible changes of scale. The first coordinate counts empty laws
and the second counts laws supported on infinite marks. An initial
law with no infinite marks is incompatible with a persistent cluster
probability if these two transitions are available.
-/

noncomputable section
namespace Scales251

abbrev Mass := ℝ × ℝ

def Options (S : Set Mass) (p : ℝ) (x : Mass) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧
    (∃ y ∈ S, x.1+a ≤ y.1 ∧ y.2 ≤ x.2) ∧
    (∃ y ∈ S, x.1+p-x.2-a ≤ y.1 ∧ y.2 ≤ x.2+a)

def value (c : ℝ) (x : Mass) := x.1-c*x.2

theorem progress {S : Set Mass} {p c h : ℝ} {x : Mass}
    (upper : x.1 ≤ 1) (cp : 0 < c) (cost : c*p = 4)
    (price : (c+2)*h = p/2) (hp : 0 < p)
    (active : 0 ≤ value c x) (next : Options S p x) :
    ∃ y ∈ S, value c x + h ≤ value c y := by
  obtain ⟨a,_,⟨u,hu,uu,uv⟩,⟨v,hv,vu,vv⟩⟩ := next
  unfold value at *
  have small : x.2 ≤ p/4 := by
    apply (mul_le_mul_iff_right₀ cp).mp
    linarith only [active,cost,upper]
  rcases le_total h a with ha|ha
  · exact ⟨u,hu,by linarith only [uu,ha,mul_le_mul_of_nonneg_left uv cp.le]⟩
  · refine ⟨v,hv,?_⟩
    linarith only [vu,small,ha,price,hp,mul_le_mul_of_nonneg_left ha cp.le,
      mul_le_mul_of_nonneg_left vv cp.le]

theorem impossible (S : Set Mass) (p : ℝ) (hp : 0 < p)
    (bounds : ∀ x ∈ S, 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2)
    (initial : ∃ x ∈ S, x.2 = 0)
    (moves : ∀ x ∈ S, Options S p x) : False := by
  let c := 4/p
  let h := (p/2)/(c+2)
  have cp : 0 < c := by unfold c; positivity
  have hh : 0 < h := by unfold h; positivity
  have cost : c*p = 4 := div_mul_cancel₀ _ hp.ne'
  have price : (c+2)*h = p/2 := mul_div_cancel₀ _ (by positivity)
  have iter (n : ℕ) : ∃ x ∈ S, (n:ℝ)*h ≤ value c x := by
    induction n with
    | zero =>
      obtain ⟨x,hx,z⟩ := initial
      exact ⟨x,hx,by simpa [value,z] using (bounds x hx).1⟩
    | succ n ih =>
      obtain ⟨x,hx,lo⟩ := ih
      have pos : 0 ≤ value c x := (show 0 ≤ (n:ℝ)*h by positivity).trans lo
      obtain ⟨y,hy,gain⟩ := progress (bounds x hx).2.1 cp cost price hp pos (moves x hx)
      refine ⟨y,hy,?_⟩
      rw [Nat.cast_succ]
      linarith only [lo,gain]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/h)
  obtain ⟨x,hx,lo⟩ := iter n
  have large := (div_lt_iff₀ hh).mp hn
  obtain ⟨_,u,v⟩ := bounds x hx
  unfold value at lo
  linarith only [large,lo,u,mul_nonneg cp.le v]

#print axioms Scales251.progress
#print axioms Scales251.impossible
end Scales251
