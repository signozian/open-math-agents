import Tally

/-!
The last height in a band need not be small. Discarding 4j+25 ranks
gives a mean bound in terms of the measured span, with cost at most one.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251
open BandLength251 (length)

def guard (j : ℕ) := 4*j+24
def keep (j : ℕ) := 2^j-(guard j+1)

theorem tail_room (j : ℕ) (hj : 32 ≤ j) :
    10000*(guard j+2) ≤ 2^j := by
  unfold guard
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ i _ ih => rw [pow_succ]; omega

theorem end_error (j : ℕ) :
    100*((p (2*2^j):ℝ)+8)^2 / (2:ℝ)^guard j ≤ 1 := by
  let N := (2:ℕ)^j
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from pow_pos (show 0<(2:ℕ) by decide) j)
  have size := Prior.nth_prime_le (2*N)
  change (p (2*N):ℝ) ≤ _ at size
  push_cast at size
  have upper : (p (2*N):ℝ)+8 ≤ 280*(N:ℝ)^2 := by
    nlinarith only [size,one,sq_nonneg ((N:ℝ)-1)]
  have heq : (2:ℝ)^guard j= (N:ℝ)^4*16777216 := by
    rw [guard,pow_add,mul_comm (4:ℕ) j,pow_mul,show (2:ℝ)^j=N by simp [N]]
    norm_num
  rw [div_le_one (by positivity),heq]
  have sq := pow_le_pow_left₀ (by positivity) upper 2
  change 100*((p (2*N):ℝ)+8)^2 ≤ _
  linarith only [sq,show 0 ≤ (N:ℝ)^4 by positivity]

theorem measured (j : ℕ) (hj : 32 ≤ j) :
    (∑ i ∈ range (keep j), G (2^j+i+1)) ≤ (length j:ℝ)+1 := by
  have room := tail_room j hj
  have id : 2^j+1+keep j+guard j=2*2^j := by unfold keep;omega
  have le : p (2^j) ≤ p (2*2^j) := p_strictMono.monotone (by omega)
  have before : (p (2^j):ℝ) ≤ p (2^j+1) := by
    exact_mod_cast p_strictMono.monotone (Nat.le_succ (2^j))
  have b := Predictor251.finite_mass (2^j+1) (keep j) (guard j)
  rw [Predictor251.span,id] at b
  simp only [show ∀ i : ℕ, 2^j+1+i=2^j+i+1 by intro i;omega] at b
  rw [length,Nat.cast_sub le]
  linarith only [b,end_error j,before]

theorem count_lower (j a : ℕ) (hj : 32 ≤ j) (ap : 0 < a) :
    (keep j:ℝ)-((length j:ℝ)+1)/(2*a) ≤ targets a (2^j) (2^j) := by
  have cmp (e : ℕ) : 1-G e/(2*a) ≤ openHeight a e := by
    unfold openHeight
    split_ifs with h
    · exact sub_le_self _ (div_nonneg (G_pos _).le (by positivity))
    · have low : 1 ≤ G e/(2*a) := (one_le_div (by positivity)).mpr (not_lt.mp h)
      linarith
  have sum := sum_le_sum (s:=range (keep j)) (fun i _ => cmp (2^j+i+1))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← Finset.sum_div] at sum
  have total := div_le_div_of_nonneg_right (measured j hj)
    (show (0:ℝ) ≤ 2*a by positivity)
  have sub : range (keep j) ⊆ range (2^j) := range_mono (Nat.sub_le _ _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f:=fun i => openHeight a (2^j+i+1)) sub (fun i _ _ => (height_range _ _).1))
  linarith only [sum,total]

/-- These two comparisons can be checked without any tail information. -/
def Calibrated (j a : ℕ) : Prop :=
  0 < a ∧ (length j:ℝ) ≤ (87/50)*(a:ℝ)*(2:ℝ)^j ∧
  (a:ℝ)*(2:ℝ)^j ≤ (117/200)*(length j:ℝ)

theorem target_supply (j a : ℕ) (hj : 32 ≤ j) (cal : Calibrated j a) :
    (129/1000:ℝ)*(2:ℝ)^j ≤ targets a (2^j) (2^j) := by
  obtain ⟨ap,up,_⟩ := cal
  have al : (1:ℝ) ≤ a := by exact_mod_cast ap
  have time := tail_room j hj
  have cost : (10000:ℝ)*((guard j:ℝ)+2) ≤ 2^j := by exact_mod_cast time
  have id : (keep j:ℝ)=(2:ℝ)^j-((guard j:ℝ)+1) := by
    rw [keep,Nat.cast_sub (by omega)]
    push_cast
    rfl
  have drop : ((length j:ℝ)+1)/(2*a) ≤ (87/100)*(2:ℝ)^j+1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [up,al]
  refine le_trans ?_ (count_lower j a hj ap)
  rw [id]
  linarith only [cost,drop,show 0 ≤ (2:ℝ)^j by positivity]

#print axioms Boolean251.end_error
#print axioms Boolean251.measured
#print axioms Boolean251.count_lower
#print axioms Boolean251.target_supply
end Boolean251
