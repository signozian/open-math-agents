import Prefix

/-!
Count the marked prime endpoints and the ordinary locations using
the same residue rule. The cost at the far end of each gap telescopes.
-/

noncomputable section
namespace Boolean251.Profile
open Finset Remote251 Spectrum251
open BandLength251 (length)
variable (b : Profile) {M k d : ℕ}

def hits (s l : ℕ) := ∑ i ∈ range l, b.mark (G (s+i+1))
def clipped (s l : ℕ) := ∑ i ∈ range l, min (G (s+i+1)) b.P

theorem at_prime (j i : ℕ) (fits : k ≤ 2^j) (cfg : b.Match M k d)
    (int : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    check M k d (last j i)=b.mark (G (2^j+i+1)) := by
  have p1 := p_strictMono (show 2^j+i < 2^j+i+1 by omega)
  have p2 := last_eq j i
  have rank := previous_eq (2^j+i) (last j i) (by omega) (by omega)
  have eq : last j i-p (2^j+i)+1=g (2^j+i) := by unfold g; omega
  rw [check,rank,eq,b.flag_eq M k d _ _ (by omega) cfg int,← G_succ]

theorem selected (j : ℕ) (S : Finset ℕ) (cover : Covers j S)
    (fits : k ≤ 2^j) (cfg : b.Match M k d) (int : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    b.hits (2^j) (2^j) ≤ tally M k d S := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=check M k d) (cover_image cover)
    (fun _ _ _ => flag_lower _ _ _ _ _)
  rw [sum_image (injective_last j).injOn] at h
  simp_rw [fun i => b.at_prime j i fits cfg int] at h
  exact h

theorem interval (e : ℕ) (fits : k ≤ e) (cfg : b.Match M k d)
    (int : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    (∑ y ∈ Ico (p e) (p (e+1)), check M k d y) ≤ b.c*(g e)+
      (b.primitive (2*G e)-b.primitive (G (e+1))) := by
  have eq : (∑ y ∈ Ico (p e) (p (e+1)), check M k d y) =
      ∑ i ∈ range (g e), b.mark (G (e+1)+i) := by
    rw [sum_Ico_eq_sum_range,← sum_range_reflect
      (fun i => b.mark (G (e+1)+i)) (g e)]
    apply sum_congr rfl
    intro i hi
    have low : i < p (e+1)-p e := mem_range.mp hi
    have bound : i+1 ≤ g e := mem_range.mp hi
    rw [check,previous_eq e _ (by omega) (by omega),Nat.add_sub_cancel_left,
      b.flag_eq _ _ _ _ _ fits cfg int]
    congr 1
    rw [G_succ,show g e-1-i=g e-(i+1) by omega,Nat.cast_sub bound]
    push_cast
    ring
  rw [eq]
  have z := b.span (G (e+1)) (g e)
  rw [show G (e+1)+g e=2*G e by linarith only [G_succ e]] at z
  exact z

theorem total (s l : ℕ) (fits : k ≤ s) (cfg : b.Match M k d)
    (int : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    (∑ y ∈ Ico (p s) (p (s+l)), check M k d y) ≤
      b.c*((p (s+l):ℝ)-p s) +
      (b.primitive (2*G s)-b.primitive (2*G (s+l))) +
      (b.q*b.H*b.hits s l-b.r*b.H*l+(b.r-b.c)*b.clipped s l+2*l) := by
  induction l with
  | zero => simp [hits,clipped]
  | succ l ih =>
    have here := b.interval (s+l) (by omega) cfg int
    have change := b.arc (G (s+l+1)) (G_pos _).le
    have step : (g (s+l):ℝ) = (p (s+l+1):ℝ)-p (s+l) := by
      exact Nat.cast_sub (p_strictMono.monotone (by omega))
    rw [step] at here
    rw [← Nat.add_assoc,← sum_Ico_consecutive _
      (p_strictMono.monotone (show s ≤ s+l by omega)) (p_strictMono.monotone (by omega))]
    unfold hits clipped at ih ⊢
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ]
    linarith only [here,change,ih]

theorem clipped_le (j : ℕ) (hj : 32 ≤ j) :
    b.clipped (2^j) (2^j) ≤ (length j:ℝ)+1+((guard j:ℝ)+1)*b.P := by
  let m := keep j
  let z := guard j+1
  have eq : m+z=2^j := Nat.sub_add_cancel (by
    have := tail_room j hj
    omega)
  have first : (∑ i ∈ range m, min (G (2^j+i+1)) b.P) ≤ (length j:ℝ)+1 :=
    (sum_le_sum (s:=range m) fun i _ => min_le_left (G (2^j+i+1)) b.P).trans (measured j hj)
  have last : (∑ i ∈ range z, min (G (2^j+(m+i)+1)) b.P) ≤ ((guard j:ℝ)+1)*b.P := by
    have h := sum_le_sum (s:=range z) fun i _ => min_le_right (G (2^j+(m+i)+1)) b.P
    rw [sum_const,card_range,nsmul_eq_mul] at h
    simpa [z] using h
  rw [show b.clipped (2^j) (2^j)=b.clipped (2^j) (m+z) by rw [eq],clipped,sum_range_add]
  exact add_le_add first last

#print axioms Boolean251.Profile.selected
#print axioms Boolean251.Profile.interval
#print axioms Boolean251.Profile.total
#print axioms Boolean251.Profile.clipped_le
end Boolean251.Profile
