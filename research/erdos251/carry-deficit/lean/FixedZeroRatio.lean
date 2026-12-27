import ExactSaturation

/-!
All predicates below are finite integer tests at each scale.
The strong alternative includes arbitrary multipliers through
a common exponential bound. The weak one needs just one missing
pair from a single admissible comparison at unbounded scales.
-/
noncomputable section
namespace Carry251
open Remote251 Zero251 Collision251

def Drop (Q : ℕ) := ∃ a r : ℕ, Scale Q a ∧ factor Q ∣ a ∧ Window Q r ∧
  observed Q a r < baseline Q r

def Gain (Q : ℕ) := 32 ≤ Q ∧ ∀ a : ℕ, 0 < a → a ≤ 2^(3*Q) →
  ∃ r : ℕ, Window Q r ∧ Active Q a r ∧
      16*observed Q a r ≤ 15*baseline Q r

theorem basic_scale {Q : ℕ} (h : 32 ≤ Q) : Scale Q (factor Q) := by
  have f := factor_bounds (by omega : 0 < Q)
  refine ⟨h,f.1,f.2.trans ?_⟩
  exact (Nat.lt_two_pow_self (n:=Q)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem strong_law (h : Irrational classicalTotal) : Cofinal (fun n => Gain (2^n)) := by
  intro N
  obtain ⟨t,l,g⟩ := good_scales h (N+32)
  have q : 32 ≤ 2^t := by have := Nat.lt_two_pow_self (n:=t); omega
  refine ⟨t,by omega,q,?_⟩
  intro a p u
  have s : Scale (2^t) a := ⟨q,p,u⟩
  obtain ⟨r,w,v⟩ := s.active (g a p u)
  exact ⟨r,w,v,s.gain w v⟩

theorem gain_drops {Q : ℕ} (g : Gain Q) : Drop Q := by
  have s := basic_scale g.1
  obtain ⟨r,w,_,b⟩ := g.2 _ s.positive s.bound
  have p := base_positive (by have := g.1; omega : 0 < Q) r
  exact ⟨_,r,s,dvd_refl _,w,by omega⟩

theorem drop_iff :
    (type_of% @Erdos251.erdos_251) ↔ Cofinal Drop := by
  change Irrational total ↔ _
  constructor
  · intro h N
    obtain ⟨t,l,v⟩ := strong_law (sufficient (pinned_iff.mp h)) N
    exact ⟨2^t,l.trans (Nat.lt_two_pow_self (n:=t)).le,gain_drops v⟩
  · intro h
    apply pinned_iff.mpr
    apply necessary
    by_contra bad
    obtain ⟨q,eq⟩ := exists_rat_of_not_irrational bad
    obtain ⟨Q,l,a,r,g,d,w,t⟩ := h (2^q.den.factorial)
    exact t.ne (rational_saturation eq l g d w)

theorem gain_iff :
    (type_of% @Erdos251.erdos_251) ↔ Cofinal (fun t => Gain (2^t)) := by
  constructor
  · intro h
    exact strong_law (sufficient (pinned_iff.mp h))
  · intro g
    apply drop_iff.mpr
    intro N
    obtain ⟨t,l,v⟩ := g N
    exact ⟨2^t,l.trans (Nat.lt_two_pow_self (n:=t)).le,gain_drops v⟩

end Carry251
#print axioms Carry251.basic_scale
#print axioms Carry251.strong_law
#print axioms Carry251.gain_drops
#print axioms Carry251.drop_iff
#print axioms Carry251.gain_iff
