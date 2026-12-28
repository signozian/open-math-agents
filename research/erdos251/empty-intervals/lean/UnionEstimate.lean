import PacketBalance

/-!
A finite bound on the entire union away from a single possible
small denominator. Every order and the complete mask are allowed.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def costCap (n j : ℕ) := (3+5*(j+1)*(n+1))*2^(n-j)

def awayMasks (n j : ℕ) := (range n).powerset.filter fun A => 2^j < first n A
def denseMasks (n j : ℕ) := (range n).powerset.filter fun A => j ≤ A.card

variable {n L U e k j m : ℕ}

theorem many_packet_le {I : Type*} (T : Finset I) (f : I → Finset ℕ)
    {C : ℕ} (u : ∀ i ∈ T, (f i).card ≤ C) : (T.biUnion f).card ≤ T.card*C := by
  exact card_biUnion_le.trans ((sum_le_sum u).trans (by simp))

theorem active_packet {A : Finset ℕ} (l : 0 < L) (u : U < 2^n)
    (a : m ∈ Icc L U) (s : A ⊆ range n)
    (v : 2^j < first n A) (h : Hit n m A) :
    j ≤ rankBits n A ∧ rankBits n A ≤ n ∧ A ∈ packet n L U A.card (rankBits n A) := by
  obtain ⟨c,d⟩ := mem_Icc.mp a
  have z := first_hit (l.trans_le c) h
  have t : rankBits n A ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    (z.trans (d.trans u.le))
  have b : j ≤ rankBits n A := by
    by_contra! w
    exact v.not_ge ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mp w.le)
  exact ⟨b,t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr s,rfl⟩,
    rfl,m,a,h⟩⟩

theorem away_count (p : 0 < L) (l : L ≤ U) (u : U < 2^n) (v : U ≤ 2*L)
    (h : Threshold n j) :
    (support n L U (awayMasks n j)).card ≤ costCap n j := by
  let K := Icc j n
  let G := fun e => K.biUnion (fun k => support n L U (packet n L U e k))
  let E := range (j+1)
  have low (e : ℕ) (he : e ∈ E) : (G e).card ≤ (n+1)*(5*2^(n-j)) := by
    have a : K.card ≤ n+1 := by
      rw [Nat.card_Icc]
      omega
    apply le_trans _ (Nat.mul_le_mul_right _ a)
    exact many_packet_le K _ (fun k hk =>
      packet_max p l u.le v h (mem_Icc.mp hk).1 (Nat.le_of_lt_succ (mem_range.mp he)))
  have high := high_orders (L:=L) (j:=j) (F:=denseMasks n j) (by by_contra! zero;rw [show n=0 by omega,pow_zero] at u;omega : 0 < n) u
    (fun _ a => mem_powerset.mp (mem_filter.mp a).1)
    (fun _ a => (mem_filter.mp a).2)
  have sub : support n L U (awayMasks n j) ⊆
      support n L U (denseMasks n j) ∪ E.biUnion G := by
    intro m hm
    obtain ⟨a,d,A,s,x⟩ := support_iff.mp hm
    obtain ⟨s',q⟩ := mem_filter.mp s
    rcases le_total j A.card with z|z
    · exact mem_union_left _ (support_iff.mpr ⟨a,d,A,mem_filter.mpr ⟨s',z⟩,x⟩)
    obtain ⟨r,t,b⟩ := active_packet p u (mem_Icc.mpr ⟨a,d⟩) (mem_powerset.mp s') q x
    exact mem_union_right _ (mem_biUnion.mpr ⟨A.card,mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨rankBits n A,mem_Icc.mpr ⟨r,t⟩,support_iff.mpr ⟨a,d,A,b,x⟩⟩⟩)
  have b := many_packet_le E G low
  rw [show E.card=j+1 from card_range _] at b
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  exact (Nat.add_le_add high b).trans (le_of_eq (by unfold costCap; ring))

end Interval251
#print axioms Interval251.many_packet_le
#print axioms Interval251.active_packet
#print axioms Interval251.away_count
