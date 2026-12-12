import Band

/-!
Sample locations are the integers y immediately before the tested n=y+1.
The index of the last known prime is obtained from the count up to y.
The calibration a is kept as a parameter throughout the comparison.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251 Spectrum251
open Boundary251 (multiplier)
open BandLength251 (length)

def band (j : ℕ) := Ico (p (2^j)) (p (2*2^j))

def forecast (a k d y : ℕ) :=
  bit a (readLimit (previous y) k d) (y-p (previous y)+1)

def yes (j a y : ℕ) := forecast a (width j) (multiplier j) y

def number (j a : ℕ) (S : Finset ℕ) := ∑ y ∈ S, yes j a y

def proportion (j a : ℕ) (S : Finset ℕ) := number j a S / S.card

def Covers (j : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ band j ∧ ∀ y ∈ band j, (y+1).Prime → y ∈ S

theorem size (j : ℕ) : (band j).card=length j := Nat.card_Ico _ _

theorem yes_range (j a y : ℕ) : 0 ≤ yes j a y ∧ yes j a y ≤ 1 :=
  bit_range _ _ _

theorem nonnegative (j a : ℕ) (S : Finset ℕ) : 0 ≤ number j a S :=
  sum_nonneg fun _ _ => (yes_range _ _ _).1

theorem one_interval (a k d e : ℕ) :
    occupied a k d e =
      ∑ y ∈ Ico (p e) (p (e+1)), forecast a k d y := by
  rw [occupied,duration,Finset.sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  have sm : i < p (e+1) - p e := mem_range.mp hi
  rw [forecast,previous_eq e _ (by omega) (by omega),Nat.add_sub_cancel_left,deadline_formula]

theorem intervals (a k d s l : ℕ) :
    flags a k d s l =
      ∑ y ∈ Ico (p s) (p (s+l)), forecast a k d y := by
  induction l with
  | zero => simp [flags]
  | succ l ih =>
    rw [flags,sum_range_succ,← flags,ih,one_interval,Nat.add_assoc s l 1]
    exact Finset.sum_Ico_consecutive _
      (p_strictMono.monotone (by omega))
      (p_strictMono.monotone (by omega))

theorem all_locations (j a : ℕ) :
    number j a (band j)=flags a (width j) (multiplier j) (2^j) (2^j) := by
  rw [intervals,← two_mul,number,band]
  rfl

def last (j i : ℕ) := p (2^j+i+1) - 1

theorem last_eq (j i : ℕ) : last j i+1=p (2^j+i+1) :=
  Nat.sub_add_cancel (by
    have := p_strictMono (show 2^j+i < 2^j+i+1 by omega)
    omega)

theorem last_prime (j i : ℕ) : (last j i+1).Prime := by
  rw [last_eq]
  exact Nat.prime_nth_prime _

theorem last_mem (j i : ℕ) (hi : i < 2^j) : last j i ∈ band j := by
  have lo := p_strictMono (show 2^j < 2^j+i+1 by omega)
  have up := p_strictMono.monotone (show 2^j+i+1 ≤ 2*2^j by omega)
  have eq := last_eq j i
  exact mem_Ico.mpr ⟨by omega,by omega⟩

theorem injective_last (j : ℕ) : Function.Injective (last j) := by
  intro i k h
  have eq : p (2^j+i+1)=p (2^j+k+1) := by rw [← last_eq,← last_eq,h]
  have := p_strictMono.injective eq
  omega

theorem recorded_eq (j a i : ℕ) : yes j a (last j i)=
    recorded a (width j) (multiplier j) (2^j+i) := by
  have p1 := p_strictMono (show 2^j+i < 2^j+i+1 by omega)
  have p2 := last_eq j i
  have rank := previous_eq (2^j+i) (last j i) (by omega) (by omega)
  have eq : last j i-p (2^j+i)+1=g (2^j+i) := by unfold g; omega
  rw [yes,forecast,recorded,rank,eq,deadline_formula]

theorem cover_image {j : ℕ} {S : Finset ℕ} (cover : Covers j S) :
    (range (2^j)).image (last j) ⊆ S := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact cover.2 _ (last_mem j i (mem_range.mp hi)) (last_prime j i)

theorem population_lower {j : ℕ} {S : Finset ℕ} (cover : Covers j S) :
    2^j ≤ S.card := by
  have c := card_le_card (cover_image cover)
  rw [card_image_of_injective _ (injective_last j),card_range] at c
  exact c

theorem on_subset (j a : ℕ) (S : Finset ℕ) (cover : Covers j S) :
    hits a (width j) (multiplier j) (2^j) (2^j) ≤ number j a S := by
  have bound := sum_le_sum_of_subset_of_nonneg (f:=yes j a) (cover_image cover)
    (fun i _ _ => (yes_range _ _ _).1)
  rw [sum_image (injective_last j).injOn] at bound
  simp_rw [recorded_eq] at bound
  exact bound

#print axioms Boolean251.all_locations
#print axioms Boolean251.population_lower
#print axioms Boolean251.on_subset
end Boolean251
