import ReturnLaw

/-!
When the replacement belongs to the preceding prime-free gap it is
a composite integer and preserves strict order. The supply of such
gaps is a separate arithmetic input to the converse.
-/
noncomputable section
namespace Info251
open Remote251 Zero251 Filter Finset

def GapAt (i h : ℕ) : Prop :=
  0 < i ∧ ∑ k ∈ range h, G (i+1+k) < g (i-1)

def GapSupply : Prop := ∀ h : ℕ, 0 < h → ∀ N : ℕ, ∃ i ≥ N, GapAt i h

def GapReturns (d h : ℕ) : Prop :=
  ∀ N : ℕ, ∃ i ≥ N, 0 < i ∧ ∃ z : ℕ, p (i-1) < z ∧ z < p i ∧
    ¬z.Prime ∧ Pass i h d z

variable {d h D i : ℕ}

theorem between_not_prime {z : ℕ} (l : p (i-1) < z) (r : z < p i) : ¬z.Prime := by
  intro pr
  have a : p (Nat.count Nat.Prime z) = z := Nat.nth_count pr
  rw [← a] at l r
  have x := p_strictMono.lt_iff_lt.mp l
  have y := p_strictMono.lt_iff_lt.mp r
  omega

theorem GapReturns.near (y : GapReturns d h) : Returns d h 1 := by
  intro N
  obtain ⟨j,v,_,z,l,r,_,t⟩ := y N
  have pos : 0 < z := lt_of_le_of_lt (Nat.zero_le _) l
  refine ⟨j,v,z,?_,by exact_mod_cast r,t⟩
  rw [sub_self,zero_mul]
  exact_mod_cast pos

theorem gap_return_law (supply : GapSupply) (hd : 0 < d) (hp : 0 < h)
    (red : Reduced D (T i)) (odd : Nat.Coprime 2 D) :
    GapReturns d h ↔ Grid d ∧ (D:ℤ) ∣ 2^h-1 := by
  constructor
  · exact fun g => (return_law hd hp red odd (by norm_num : (0:ℝ) < 1) le_rfl).mp g.near
  · rintro ⟨grid,per⟩ N
    obtain ⟨j,b,jp,g⟩ := supply h hp (max (max N i) h)
    obtain ⟨x,l,r,e⟩ := (gap_extension red odd (by omega : i ≤ j) jp hp g).mpr per
    have l₁ : p (j-1) < x.toNat := by omega
    have r₁ : x.toNat < p j := by omega
    refine ⟨j,by omega,jp,x.toNat,l₁,r₁,between_not_prime l₁ r₁,?_⟩
    rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ x)]
    exact exact_pass jp (by omega) e grid

theorem gap_pinned (supply : GapSupply) :
    (type_of% @Erdos251.erdos_251) ↔ ∀ d : ℕ, 0 < d → ∀ h : ℕ, 0 < h → ¬GapReturns d h := by
  rw [pinned_returns (by norm_num : (0:ℝ) < 1) le_rfl]
  constructor
  · exact fun no d hd h hp y => no d hd h hp y.near
  · intro no d hd h hp y
    obtain ⟨⟨u,e⟩,_⟩ := y.exact hd le_rfl 0
    have rat : classicalTotal = ((u / (d:ℚ) : ℚ):ℝ) := by
      push_cast
      rw [eq_div_iff (by positivity),mul_comm]
      exact e
    obtain ⟨j,B,_,od,red,_⟩ := stable_denominator rat
    exact no d hd h hp ((gap_return_law supply hd hp (red j le_rfl) od).mpr
      ((return_law hd hp (red j le_rfl) od (by norm_num : (0:ℝ) < 1) le_rfl).mp y))

end Info251
#print axioms Info251.between_not_prime
#print axioms Info251.gap_return_law
#print axioms Info251.gap_pinned
