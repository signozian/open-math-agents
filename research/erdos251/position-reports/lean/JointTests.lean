import UniformMarginals

/-!
Marginal equality for real products implies equality of the means
of all real-valued functions of the corresponding coordinates.
-/
noncomputable section
namespace Report251
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
    [∀ i, Fintype (T i)] {q : ℕ} {w : Row T → ℝ}

def Agrees (w : Row T → ℝ) (f : Row T → ℝ) :=
  (∑ x, w x * f x) = avg f

theorem Exact.observation (ok : Exact T q w) (B : Finset ι) (n : B.card ≤ q)
    (g : Row T → ℝ) (reads : ∀ x y, (∀ i ∈ B, x i = y i) → g x = g y) :
    Agrees w g := by
  classical
  let key (x : Row T) : (i : B) → T i := fun i => x i
  have eq (x y : Row T) : key x = key y ↔ ∀ i ∈ B, x i = y i := by
    refine ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => ?_⟩
    exact funext fun i => h i i.property
  rw [Agrees,avg,mul_sum,← Finset.sum_fiberwise univ key,
    ← Finset.sum_fiberwise univ key (fun x : Row T => share (Row T)*g x)]
  apply sum_congr rfl
  intro t _
  by_cases h : ∃ y, key y = t
  · obtain ⟨y,rfl⟩ := h
    have fs := filter_congr (s := (univ : Finset (Row T))) (fun x _ => eq x y)
    rw [fs]
    have r := congrArg (fun a => a * g y) (ok.cylinder B n y)
    simp only [sum_mul] at r
    calc
      _ = ∑ x : Row T with ∀ i ∈ B, x i = y i, w x * g y :=
        sum_congr rfl fun x hx => by rw [reads x y (mem_filter.mp hx).2]
      _ = _ := r.trans (sum_congr rfl fun x hx => by rw [reads x y (mem_filter.mp hx).2])
  · have none : univ.filter (fun x => key x = t) = ∅ := by
      ext x
      simp [show key x ≠ t from fun e => h ⟨x,e⟩]
    rw [none,sum_empty,sum_empty]

theorem Agrees.sum {α : Type*} (S : Finset α) (f : α → Row T → ℝ)
    (ok : ∀ j ∈ S, Agrees w (f j)) :
    Agrees w (fun x => ∑ j ∈ S, f j x) := by
  unfold Agrees
  simp only [avg,mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset (Row T))) (t := S)]
  apply sum_congr rfl
  intro j hj
  simpa only [Agrees,avg,mul_sum] using ok j hj

theorem Agrees.add {f g : Row T → ℝ} (hf : Agrees w f) (hg : Agrees w g) :
    Agrees w (fun x => f x + g x) := by
  simp only [Agrees,avg] at *
  rw [show (∑ x, w x*(f x+g x)) = (∑ x, w x*f x) + ∑ x, w x*g x by
    simp only [mul_add,sum_add_distrib]]
  rw [hf,hg,sum_add_distrib,mul_add]

end Report251
#print axioms Report251.Exact.observation
#print axioms Report251.Agrees.sum
#print axioms Report251.Agrees.add
