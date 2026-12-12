import BiasEstimate

/-!
Select a sample by small factors. The adaptive version stops at the
first cutoff with at most 3N/2 survivors. Its existence uses the
elementary endpoint bound and the least factor of a composite.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251

def survivors (j z : ℕ) := (band j).filter (fun y => z < (y+1).minFac)
def fixedCut (j : ℕ) := 2^(2*j/5)

theorem survivors_cover (j z : ℕ) (hz : z ≤ p (2^j)) :
    Covers j (survivors j z) := by
  refine ⟨filter_subset _ _,?_⟩
  intro y hy prime
  have p := (mem_Ico.mp hy).1
  exact mem_filter.mpr ⟨hy,by rw [prime.minFac_eq]; omega⟩

theorem fixed_cover (j : ℕ) : Covers j (survivors j (fixedCut j)) := by
  refine survivors_cover j _ (le_trans ?_ (p_strictMono.id_le (2^j)))
  exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 2*j/5 ≤ j by omega)

theorem below_square (j : ℕ) (hj : 32 ≤ j) :
    p (2*2^j) ≤ p (2^j)^2 := by
  have h : p (2*2^j) ≤ 32*2^j*j := by
    exact_mod_cast BandLength251.endpoint_bound j (by omega)
  have size := tail_room j hj
  unfold guard at size
  have bound : 32*j ≤ 2^j := by omega
  calc
    _ ≤ 32*2^j*j := h
    _ = (32*j)*2^j := by ring
    _ ≤ 2^j*2^j := Nat.mul_le_mul_right _ bound
    _ ≤ p (2^j)^2 := by
      rw [← sq]
      exact Nat.pow_le_pow_left (p_strictMono.id_le (2^j)) _

theorem primality (j y : ℕ) (hj : 32 ≤ j) (hy : y ∈ survivors j (p (2^j))) :
    (y+1).Prime := by
  obtain ⟨mem,free⟩ := mem_filter.mp hy
  have upper : y+1 ≤ p (2*2^j) := (mem_Ico.mp mem).2
  by_contra fail
  have u := (Nat.minFac_sq_le_self (Nat.succ_pos y) fail).trans
    (upper.trans (below_square j hj))
  nlinarith only [u,free]

theorem prime_location (j y : ℕ) (hy : y ∈ band j) (prime : (y+1).Prime) :
    y ∈ (range (2^j)).image (last j) := by
  let i := Nat.count Nat.Prime (y+1)
  have eq : p i = y+1 := Nat.nth_count prime
  obtain ⟨lo,up⟩ := mem_Ico.mp hy
  have a : 2^j < i := by
    by_contra! h
    have := p_strictMono.monotone h
    omega
  have b : i ≤ 2*2^j := by
    by_contra! h
    have := p_strictMono h
    omega
  refine mem_image.mpr ⟨i-2^j-1,mem_range.mpr (by omega),?_⟩
  rw [last,show 2^j+(i-2^j-1)+1=i by omega,eq,Nat.add_sub_cancel]

theorem stop_bound (j : ℕ) (hj : 32 ≤ j) :
    (survivors j (p (2^j))).card=2^j := by
  have cover := survivors_cover j _ le_rfl
  have sub : survivors j (p (2^j)) ⊆ (range (2^j)).image (last j) := by
    intro y hy
    exact prime_location j y (cover.1 hy) (primality j y hj hy)
  rw [Finset.Subset.antisymm sub (cover_image cover),
    card_image_of_injective _ (injective_last j),card_range]

def stops (j z : ℕ) : Prop :=
  z ≤ p (2^j) ∧ 2*(survivors j z).card ≤ 3*2^j

theorem can_stop (j : ℕ) (hj : 32 ≤ j) : ∃ z, stops j z :=
  ⟨p (2^j),le_rfl,by rw [stop_bound _ hj];omega⟩

def cutoff (j : ℕ) : ℕ := by
  classical
  exact if h : 32 ≤ j then Nat.find (can_stop j h) else 0

def sample (j : ℕ) := survivors j (cutoff j)

theorem first_stop (j : ℕ) (hj : 32 ≤ j) :
    stops j (cutoff j) ∧ ∀ z < cutoff j, ¬ stops j z := by
  classical
  rw [cutoff,dif_pos hj]
  exact ⟨Nat.find_spec _,fun _ hz => Nat.find_min _ hz⟩

theorem proper (j : ℕ) (hj : 32 ≤ j) :
    Covers j (sample j) ∧ 2*(sample j).card ≤ 3*2^j := by
  obtain ⟨small,thin⟩ := (first_stop j hj).1
  exact ⟨survivors_cover _ _ small,thin⟩

#print axioms Boolean251.fixed_cover
#print axioms Boolean251.stop_bound
#print axioms Boolean251.first_stop
#print axioms Boolean251.proper
end Boolean251
