import Scarcity

/-!
One deterministic comparison between a parent window and a fixed
mixture of windows at two different distances. Heights above the parent
cutoff are kept separate from the truncated first moment.
-/

noncomputable section
namespace Cell251
open Finset

structure Box where
  L : ℕ
  H : ℝ
  length : 0 < L
  large : 20000000000*(L:ℝ) ≤ H

theorem Box.positive (b : Box) : 0 < b.H :=
  lt_of_lt_of_le (by have := b.length; positivity) b.large

structure Plan (b : Box) where
  next : Box
  S : ℕ
  D : ℕ
  E : ℕ
  m : ℕ
  n : ℕ
  V : ℝ
  shift : 0 < S
  short : Scale D next.L m next.H
  long : Scale E next.L n next.H
  separation : 3*D ≤ E
  contained : S+3*E ≤ b.L
  child_room : next.H ≤ D
  jump : 10*(E:ℝ) ≤ 2^m
  variance : 1 ≤ V
  reserve : (10:ℝ)^22*V*E ≤ 2^n

variable {b : Box}

def signal (v : Data) (q : Plan b) (t : ℕ) :=
  flag (high v t 1 (10*q.D))

def output (v : Data) (q : Plan b) (t : ℕ) :=
  window v t q.D q.next.L q.next.H +
    401*window v t q.E q.next.L q.next.H + signal v q t

def coeff : ℝ := 402+1/400

theorem signal_bounds (v : Data) (q : Plan b) (t : ℕ) :
    0 ≤ signal v q t ∧ signal v q t ≤ 1 := flag_bounds _

theorem output_le (v : Data) (q : Plan b) (t : ℕ) :
    output v q t ≤ 402*401+1 := by
  unfold output
  linarith only [window_le v t q.D q.next.L q.next.H q.short.positive,
    window_le v t q.E q.next.L q.next.H q.long.positive,(signal_bounds v q t).2]

theorem empty_cost (v : Data) (z L : ℕ) (H : ℝ) (nil : ¬(row v z L).Nonempty) :
    cost v z L H = 0 := by
  have none : ¬(high v z L H).Nonempty :=
    fun a => nil (a.mono (filter_subset _ _))
  rw [cost,flag_zero _ nil,flag_zero _ none]
  ring

theorem blank (v : Data) (z L t R l : ℕ) (h : ℝ) (hr : 0 < R)
    (start : z ≤ t) (stop : t+3*R ≤ z+L) (size : l ≤ R)
    (nil : ¬(row v z L).Nonempty) :
    window v t R l h ≤ 0 := by
  apply avg_le hr
  intro i hi
  have none : ¬(row v (t+R+i) l).Nonempty :=
    fun a => nil (a.mono (sub (by omega) (by omega)))
  exact (empty_cost _ _ _ _ none).le

theorem combine (v : Data) (q : Plan b) (t : ℕ)
    (low : Low v t q.E (2^q.n)) :
    output v q t ≤ coeff := by
  have far := narrow v t q.E _ _ _ q.long low
  by_cases large : (high v t (3*q.D) (10*q.E)).Nonempty
  · have trip := q.separation
    have big : (high v t q.E (10*q.E)).Nonempty := by
      obtain ⟨i,hi⟩ := large
      obtain ⟨rowi,highi⟩ := mem_filter.mp hi
      exact ⟨i,mem_filter.mpr ⟨sub le_rfl (by omega) rowi,highi⟩⟩
    have a := sparse v t q.E _ _ _ q.long low big
    have c := window_le v t q.D q.next.L q.next.H q.short.positive
    unfold output coeff
    linarith only [a,c,(signal_bounds v q t).2]
  · have mild : Low v t q.D (2^q.m) :=
      fun i hi => (not_high large i hi).trans_le q.jump
    by_cases atStart : (high v t 1 (10*q.D)).Nonempty
    · have dp := q.short.positive
      have hit : (high v t q.D (10*q.D)).Nonempty := by
        obtain ⟨i,hi⟩ := atStart
        obtain ⟨rowi,highi⟩ := mem_filter.mp hi
        exact ⟨i,mem_filter.mpr ⟨sub le_rfl (by omega) rowi,highi⟩⟩
      have a := sparse v t q.D _ _ _ q.short mild hit
      unfold output coeff
      linarith only [a,far,(signal_bounds v q t).2]
    · have empty : signal v q t = 0 := flag_zero _ atStart
      have a := narrow v t q.D _ _ _ q.short mild
      unfold output coeff
      linarith only [a,far,empty]

theorem local_alternative (v : Data) (q : Plan b) (z s : ℕ) (hs : s < q.S) :
    output v q (z+s) ≤ coeff * cost v z b.L b.H ∨
      (2:ℝ)^q.n ≤ bill v (z+s) (3*q.E) b.H := by
  have fits := q.contained
  have ord := q.separation
  have ep := q.long.positive
  by_cases full : (row v z b.L).Nonempty
  · by_cases hot : (high v z b.L b.H).Nonempty
    · left
      have id : cost v z b.L b.H = 401 := by
        rw [cost,flag_one _ full,flag_one _ hot]
        norm_num
      rw [id,coeff]
      linarith only [output_le v q (z+s)]
    · by_cases lim : Low v (z+s) q.E (2^q.n)
      · left
        have id : cost v z b.L b.H = 1 := by
          rw [cost,flag_one _ full,flag_zero _ hot]
          ring
        rw [id,mul_one]
        exact combine v q _ lim
      · right
        unfold Low at lim
        push Not at lim
        obtain ⟨i,hi,hu⟩ := lim
        have lt : v.u i < b.H := lt_of_not_ge (fun bad =>
          hot ⟨i,mem_filter.mpr ⟨sub (by omega) (by omega) hi,bad⟩⟩)
        exact hu.trans (charge_large _ _ _ _ _ hi lt)
  · left
    have a := blank v z b.L (z+s) q.D q.next.L q.next.H q.short.positive
      (by omega) (by omega) q.short.fits full
    have c := blank v z b.L (z+s) q.E q.next.L q.next.H q.long.positive
      (by omega) (by omega) q.long.fits full
    have sig : signal v q (z+s) = 0 := by
      apply flag_zero
      rintro ⟨i,hi⟩
      exact full ⟨i,sub (by omega) (by omega) (mem_filter.mp hi).1⟩
    rw [empty_cost _ _ _ _ full,mul_zero,output,sig]
    linarith only [a,c]

theorem young_large (w V : ℝ) (hv : 0 < V) :
    200000*w ≤ (1/100000)*(w^2/V) + (10:ℝ)^15*V := by
  field_simp
  nlinarith only [sq_nonneg (w-10000000000*V)]

theorem local_bound (v : Data) (q : Plan b) (z s : ℕ) (hs : s < q.S)
    (w : ℝ) (hw : 0 ≤ w) :
    w * output v q (z+s) ≤ coeff*cost v z b.L b.H*w +
      (1/100000)*(w^2/q.V) + ((10:ℝ)^15*q.V/2^q.n)*bill v (z+s) (3*q.E) b.H := by
  have hv : 0 < q.V := lt_of_lt_of_le zero_lt_one q.variance
  have c := (cost_bounds v z b.L b.H).1
  rcases local_alternative v q z s hs with small | large
  · have a := mul_le_mul_of_nonneg_left small hw
    have charge := charge_pos v (z+s) (3*q.E) b.H
    have b0 : 0 ≤ (1/100000)*(w^2/q.V) := by positivity
    have b1 : 0 ≤ ((10:ℝ)^15*q.V/2^q.n)*bill v (z+s) (3*q.E) b.H := by positivity
    linarith only [a,b0,b1]
  · have a := mul_le_mul_of_nonneg_left (output_le v q (z+s)) hw
    have u := mul_le_mul_of_nonneg_left large
      (show 0 ≤ (10:ℝ)^15*q.V/2^q.n by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at u
    have c1 : 0 ≤ coeff*cost v z b.L b.H*w := by unfold coeff; positivity
    linarith only [a,u,young_large w _ hv,c1,hw]

#print axioms Cell251.combine
#print axioms Cell251.local_alternative
#print axioms Cell251.local_bound
end Cell251
