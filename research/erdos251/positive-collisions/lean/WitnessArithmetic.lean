import RankBracket
import ExtraPrimes
import RunInnerLeft
import RunInnerRight
import RunOuterLeft
import RunOuterRight

/-!
Exact residues on the two certified pairs. All integer reductions
are checked in the kernel. The possible logarithmic widths are
handled before choosing any specific absolute rank.
-/
namespace Collision251

set_option maxRecDepth 8192 in
theorem inner_lengths : InnerLeft.labels0.length=256 ∧ InnerRight.labels0.length=256 :=
  ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
theorem outer_lengths : OuterLeft.labels0.length=256 ∧ OuterRight.labels0.length=256 :=
  ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
theorem outer104 : tableValue OuterLeft.labels0 OuterRight.labels0 103 =
    1277397916501421963 := by decide

set_option maxRecDepth 8192 in
theorem outer105 : tableValue OuterLeft.labels0 OuterRight.labels0 104 =
    1554795787248469027 := by decide

set_option maxRecDepth 8192 in
theorem inner113 : tableValue InnerLeft.labels0 InnerRight.labels0 112 =
    1523541322156558775 := by decide

def safeNumbers (w : ℕ) (x : ℤ) : Prop :=
  (2:ℤ)^w ≤ 2*16000000000000000*x ∧ 2*41125901746842624*x ≤ 9*2^w

set_option maxRecDepth 8192 in
theorem inner216 : safeNumbers 216 (tableDistance InnerLeft.labels0 InnerRight.labels0 216) :=
  by unfold safeNumbers; decide

set_option maxRecDepth 8192 in
theorem inner220 : safeNumbers 220 (tableDistance InnerLeft.labels0 InnerRight.labels0 220) :=
  by unfold safeNumbers; decide

set_option maxRecDepth 8192 in
theorem inner224 : safeNumbers 224 (tableDistance InnerLeft.labels0 InnerRight.labels0 224) :=
  by unfold safeNumbers; decide

end Collision251
#print axioms Collision251.outer104
#print axioms Collision251.outer105
#print axioms Collision251.inner113
#print axioms Collision251.inner216
#print axioms Collision251.inner220
#print axioms Collision251.inner224
