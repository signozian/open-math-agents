import CertifiedDrop

/-!
A single further multiplier already gives a fixed relative
deficit. Here the base is fixed in advance by the rank scale.
-/
noncomputable section
namespace Carry251
open Remote251 Zero251 Collision251 Finset
open Classical

def atOne (Q a r t : ℕ) := ((sample Q r).filter fun v =>
  score Q (a*t) v.1 - target Q (a*t) v.2=0).card

def Strict (Q : ℕ) := 32 ≤ Q ∧ ∃ r : ℕ, Window Q r ∧
  ∃ t ∈ menu Q, 16*atOne Q (factor Q) r t ≤ 15*(twins Q r).card

variable {Q a r t : ℕ}

theorem total_observed (Q a r : ℕ) :
    observed Q a r=∑ t ∈ menu Q, atOne Q a r t := by
  simp only [observed,atOne,hits,card_filter]
  exact sum_comm

theorem choose_one (g : 16*observed Q a r ≤ 15*baseline Q r) :
    ∃ t ∈ menu Q, 16*atOne Q a r t ≤ 15*(twins Q r).card := by
  have u : (menu Q).Nonempty := card_pos.mp (by rw [menu_size]; positivity)
  apply exists_le_of_sum_le (f:=fun t => 16*atOne Q a r t)
    (g:=fun _ => 15*(twins Q r).card) u
  rw [← mul_sum,← total_observed,sum_const,smul_eq_mul,show
    (menu Q).card*(15*(twins Q r).card)=15*baseline Q r by rw [baseline]; ring]
  exact g

theorem Scale.at_grid (h : Scale Q a) (w : Window Q r)
    {z : ℤ} (e : (a:ℝ)*classicalTotal=z) (p : t ∈ menu Q) :
    atOne Q a r t=(twins Q r).card := by
  unfold atOne twins
  congr 1
  ext v
  simp only [mem_filter,sub_eq_zero]
  by_cases hv : v ∈ sample Q r
  · have b := w.right (mem_product.mp hv).1
    have c := w.right (mem_product.mp hv).2
    obtain ⟨l,u⟩ := mem_Icc.mp p
    have d : ¬ Odd (symbol Q (a*t) (v.1+1)) := by
      intro g
      have q : t ∈ missing Q a v.1 := mem_filter.mpr ⟨p,g⟩
      rw [h.no_missing e b] at q
      exact notMem_empty _ q
    rw [h.match_iff l u (by omega : v.1 ≤ 16*Q) (by omega : v.2 ≤ 16*Q)]
    simp only [d,not_false_eq_true,and_true,equalGap]
  · simp only [hv,false_and]

theorem Gain.strict (g : Gain Q) : Strict Q := by
  have s := basic_scale g.1
  obtain ⟨r,w,_,y⟩ := g.2 _ s.positive s.bound
  exact ⟨g.1,r,w,choose_one y⟩

set_option exponentiation.threshold 4096 in
theorem certified_strict (l : 3000000000000000 ≤ Q) (u : Q ≤ 16000000000000000) :
    Strict Q := by
  have q : 32 ≤ Q := by omega
  have v : Q ≤ 2^1120 := u.trans ((show 16000000000000000 ≤ 2^60 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by decide)))
  obtain ⟨r,w,_,g⟩ := certified_gain l u (factor Q) (basic_scale q).positive
    ((factor_bounds (by omega : 0 < Q)).2.trans v)
  exact ⟨q,r,w,choose_one g⟩

theorem strict_iff :
    (type_of% @Erdos251.erdos_251) ↔ Cofinal Strict := by
  constructor
  · intro h N
    obtain ⟨t,l,g⟩ := gain_iff.mp h N
    exact ⟨2^t,l.trans (Nat.lt_two_pow_self (n:=t)).le,g.strict⟩
  · intro d
    apply pinned_iff.mpr
    apply necessary
    by_contra rat
    obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
    obtain ⟨Q,l,b,r,w,t,p,s⟩ := d (2^q.den.factorial)
    obtain ⟨z,g⟩ := cleared_factor eq l (dvd_refl _)
    rw [(basic_scale b).at_grid w g p] at s
    have v := base_positive (by omega : 0 < Q) r
    unfold baseline at v
    have := Nat.pos_of_mul_pos_right v
    omega

end Carry251
#print axioms Carry251.total_observed
#print axioms Carry251.choose_one
#print axioms Carry251.Scale.at_grid
#print axioms Carry251.Gain.strict
#print axioms Carry251.certified_strict
#print axioms Carry251.strict_iff
