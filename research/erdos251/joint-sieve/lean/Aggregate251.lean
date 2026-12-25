import Packets

/-!
A signed binomial-moment test for the pinned prime series. The gap
between the reference score and the error bound is a finite inequality.
No distribution estimate for the actual rows is assumed true here.
-/
noncomputable section
namespace Joint251
open Finset Remote251 Packet251

structure Row where
  start : ℕ
  last : ℕ
  pivot : ℕ
  firstJump : ℕ
  extraJump : ℕ
  count : ℕ
  weight : ℝ
  loss : ℝ

def Row.jump (z : Row) (i : ℕ) :=
  if i = 0 then 0 else if i = 1 then z.firstJump else z.firstJump + z.extraJump

def Row.diff (z : Row) (i : ℕ) := (p (z.start+i):ℤ) - z.pivot
def Row.rest (z : Row) (i : ℕ) := (z.diff i % 2^(i+1)).toNat

def Row.sound (z : Row) (r : ℕ) : Prop :=
  z.loss < 1 → z.pivot ≤ p (z.start + z.last) ∧
    (2:ℝ)^r * ceilingCost z.start z.last z.pivot 2 z.rest z.jump < 1

theorem Row.certificate (z : Row) (r : ℕ) (hs : z.sound r) (hl : z.loss < 1) :
    Certificate z.start z.last z.pivot 2 r 0 z.rest z.jump
      (fun i => z.diff i / 2^(i+1)) := by
  obtain ⟨hp,hc⟩ := hs hl
  refine ⟨?_,hp,by simp [jump],?_,?_,by simpa using hc⟩
  · intro i _
    have e := Int.emod_add_mul_ediv (z.diff i) (2^(i+1))
    rw [rest,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    unfold diff at *
    linarith
  · intro i j hij
    unfold jump
    split_ifs <;> omega
  · push_cast
    unfold offset
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

def observation (s : Finset ℕ) (z : ℕ → Row) (j : ℕ) :=
  ∑ i ∈ s, (z i).weight * (1-(z i).loss) * ((z i).count.choose j:ℝ)

def evaluation (q : ℕ) (c : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range (q+1), c j * (n.choose j:ℝ)

theorem select (q : ℕ) (c : ℕ → ℝ) (s : Finset ℕ) (z : ℕ → Row)
    (hw : ∀ i ∈ s, 0 ≤ (z i).weight)
    (nn : ∀ i ∈ s, 0 ≤ evaluation q c (z i).count)
    (score : 0 < ∑ j ∈ range (q+1), c j * observation s z j) :
    ∃ i ∈ s, (z i).loss < 1 := by
  have rewriteScore : (∑ j ∈ range (q+1), c j * observation s z j) =
      ∑ i ∈ s, ((z i).weight * (1-(z i).loss)) * evaluation q c (z i).count := by
    simp only [observation,evaluation,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [rewriteScore] at score
  by_contra! fail
  exact score.not_ge (sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (hw i hi) (sub_nonpos.mpr (fail i hi))) (nn i hi))

theorem calibration (q : ℕ) (c value reference err : ℕ → ℝ)
    (close : ∀ j ≤ q, |value j - reference j| ≤ err j)
    (margin : (∑ j ∈ range (q+1), |c j| * err j) <
      ∑ j ∈ range (q+1), c j * reference j) :
    0 < ∑ j ∈ range (q+1), c j * value j := by
  have step (j : ℕ) (hj : j ∈ range (q+1)) :
      c j * reference j - |c j| * err j ≤ c j * value j := by
    have h := mul_le_mul_of_nonneg_left (close j (Nat.le_of_lt_succ (mem_range.mp hj)))
      (abs_nonneg (c j))
    rw [← abs_mul] at h
    linarith [(abs_le.mp h).1]
  have up := sum_le_sum step
  rw [sum_sub_distrib] at up
  exact (sub_pos.mpr margin).trans_le up

/-- All observations at a given order are aggregated before comparison. -/
def AggregateCondition : Prop :=
  ∀ M : ℕ, ∃ (r q : ℕ) (s : Finset ℕ) (z : ℕ → Row) (c reference err : ℕ → ℝ),
    M ≤ r ∧ (∀ i ∈ s, 0 ≤ (z i).weight) ∧ (∀ i ∈ s, (z i).sound r) ∧
    (∀ i ∈ s, 0 ≤ evaluation q c (z i).count) ∧
    (∀ j ≤ q, |observation s z j - reference j| ≤ err j) ∧
    (∑ j ∈ range (q+1), |c j| * err j) < ∑ j ∈ range (q+1), c j * reference j

theorem aggregate_pinned (condition : AggregateCondition) : type_of% @Erdos251.erdos_251 := by
  apply Packet251.pinned
  intro M
  obtain ⟨r,q,s,z,c,reference,err,rm,hw,hs,nn,close,margin⟩ := condition M
  have score := calibration q c _ reference err close margin
  obtain ⟨i,hi,success⟩ := select q c s z hw nn score
  exact ⟨(z i).start,(z i).last,(z i).pivot,2,r,(z i).rest,(z i).jump,_,
    rm,(z i).certificate r (hs i hi) success⟩

end Joint251
#print axioms Joint251.Row.certificate
#print axioms Joint251.aggregate_pinned
