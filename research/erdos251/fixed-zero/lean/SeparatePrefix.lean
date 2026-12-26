import OmissionCode

/-!
At the first different decision, compare each path with the common
prefix. Codes of the same length recover the entire early omission set.
-/
noncomputable section
namespace Zero251
open Erase251 Remote251 Finset
variable {A C : Finset ℕ} {n k b d i m : ℕ}

theorem Safe.code_diff (s : Safe n k b d) (ha : A ∈ sample n k d)
    (hc : C ∈ sample n k d) (ca : (early n A).card = m) (cc : (early n C).card = m)
    (hi : i ∈ early n A) (notC : i ∉ early n C)
    (hist : ∀ j < i, j ∈ early n A ↔ j ∈ early n C) :
    code b m s.depth (early n A) ≠ code b m s.depth (early n C) := by
  intro equal
  have lt : i < n := (mem_filter.mp hi).2
  obtain ⟨j,hj,ij,eq,none⟩ := next_drop (ca.trans cc.symm) hi notC hist
  have jl : j < n := (mem_filter.mp hj).2
  have al : order (early n A) i < m := (order_lt hi).trans_eq ca
  have bl : order (early n C) j < m := (order_lt hj).trans_eq cc
  have slot_eq : letter b (kept A i) = letter b (kept C j) := by
    rw [← code_at s.depth hi al,← code_at s.depth hj bl,equal]
    exact congrArg (fun x : Fin m => (code b m s.depth (early n C) x).val)
      (Fin.ext eq)
  have l : kept A i < kept C j := by
    rw [prefix_ord A lt.le,prefix_ord C jl.le] at eq
    have a := sizes A i
    have c := sizes C j
    omega
  obtain ⟨big,far⟩ := same_letter l slot_eq
  have f : front A i = front C j := by
    have x (t : ℕ) (t1 : t < i) : t ∈ A ↔ t ∈ C := by
      simpa only [early,mem_filter,t1.trans lt,and_true] using hist t t1
    exact (before x).trans (unchanged ij.le (fun t h1 h2 h3 =>
      none t h1 h2 (mem_filter.mpr ⟨h3,h2.trans jl⟩))).symm
  exact s.no_far ha hc (mem_filter.mp hi).1 lt (by omega : j ≤ 2*n) f big far

theorem Safe.early_eq (s : Safe n k b d) (ha : A ∈ sample n k d)
    (hc : C ∈ sample n k d) (ca : (early n A).card = m) (cc : (early n C).card = m)
    (same : code b m s.depth (early n A) = code b m s.depth (early n C)) :
    early n A = early n C := by
  by_contra ne
  obtain ⟨j,h,ac|ca'⟩ := first_difference ne
  · exact s.code_diff ha hc ca cc ac.1 ac.2 h same
  · exact s.code_diff hc ha cc ca ca'.1 ca'.2 (fun l lt => (h l lt).symm) same.symm

def prefixes (n k d m : ℕ) :=
  ((sample n k d).image (early n)).filter (fun E => E.card = m)

theorem Safe.prefix_bound (s : Safe n k b d) (m : ℕ) :
    (prefixes n k d m).card ≤ (2*b)^m := by
  classical
  have inj : Set.InjOn (code b m s.depth) (prefixes n k d m) := by
    intro E he F hf eq
    obtain ⟨ha,eu⟩ := mem_filter.mp he
    obtain ⟨hc,fu⟩ := mem_filter.mp hf
    obtain ⟨A,inA,rfl⟩ := mem_image.mp ha
    obtain ⟨C,inC,rfl⟩ := mem_image.mp hc
    exact s.early_eq inA inC eu fu eq
  have h := card_le_univ ((prefixes n k d m).image (code b m s.depth))
  rw [card_image_iff.mpr inj,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  exact h

end Zero251
#print axioms Zero251.Safe.early_eq
#print axioms Zero251.Safe.prefix_bound
