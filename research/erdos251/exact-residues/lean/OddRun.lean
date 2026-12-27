import FinalSymbols

/-!
The length of a run of odd integers is bounded using only the
cardinality of the terminal input segments. The bound does not
assume independence of prime labels or an infinite tail.
-/
noncomputable section
namespace Peak251
open Finset Erase251 Remote251

def outputs (n e : ℕ) := (powersetCard e (range n)).image fun A => closed A n

def residues (n e l : ℕ) := (outputs n e).image fun a => a % 2^l

theorem support {n e l : ℕ} (length : e+l ≤ n) :
    (residues n e l).card ≤ (e+l).choose l := by
  let T := powersetCard l (Ico (n-e-l) n)
  let H (U : Finset ℕ) := readSet U n % 2^l
  have incl : residues n e l ⊆ T.image H := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hw
    obtain ⟨base,count⟩ := mem_powersetCard.mp hA
    have keep : kept A n = n-e := by rw [kept_eq _ _ base,count]
    obtain ⟨U,u,c,f⟩ := final_symbols A (n:=n) (l:=l) (by omega)
    rw [keep] at u
    exact mem_image.mpr ⟨U,mem_powersetCard.mpr ⟨u,c⟩,f.symm⟩
  have num : T.card = (e+l).choose l := by
    unfold T
    rw [card_powersetCard,Nat.card_Ico,show n-(n-e-l)=e+l by omega]
  exact (card_le_card incl).trans (card_image_le.trans num.le)

theorem consecutive_bound {n e l u : ℕ} (length : e+(l+1) ≤ n)
    (span : ∀ j < 2^l, u+2*j ∈ outputs n e) :
    2^l ≤ (e+l+1).choose (l+1) := by
  have a : (range (2^l)).card ≤ (residues n e (l+1)).card := by
    apply card_le_card_of_injOn (fun j => (u+2*j) % 2^(l+1))
    · intro j hj
      exact mem_image.mpr ⟨u+2*j,span j (mem_range.mp hj),rfl⟩
    · intro j hj k hk eq
      have g : u+2*j ≡ u+2*k [MOD 2^(l+1)] := eq
      have f := Nat.ModEq.add_left_cancel' u g
      have s := Nat.ModEq.eq_of_lt_of_lt f
        (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) (by decide))
        (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) (by decide))
      omega
  rw [card_range] at a
  rw [Nat.add_assoc]
  exact a.trans (support length)

end Peak251
#print axioms Peak251.support
#print axioms Peak251.consecutive_bound
