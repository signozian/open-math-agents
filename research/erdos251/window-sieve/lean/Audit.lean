import Dichotomy
import Packets
import GrowingBit
import LowerBound

/-!
Composition against the pinned target and the two precise open hypotheses.
The theorem states the conditional implication. No proof of the two remaining
prime-distribution hypotheses is assumed elsewhere in the archive.
-/
namespace Audit251

open OMA.R_Erdos251_erdos_251_R3_H1_R1 (H1 H2)

theorem one_window (large : H1) (grows : H2) : type_of% @Erdos251.erdos_251 :=
  OMA.R_Erdos251_erdos_251_R3.main
    (OMA.R_Erdos251_erdos_251_R3_H1_R1.main large grows)
    OMA.R_Erdos251_erdos_251_R3.polynomial_growth

#print axioms Predictor251.finite_lower
#print axioms Predictor251.pinned
#print axioms Dichotomy251.pinned_iff
#print axioms Dichotomy251.single_trial_iff
#print axioms Audit251.one_window
#print axioms OMA.R_Erdos251_erdos_251_R3_H1_R1.main
#print axioms Boundary251.lower
#print axioms Boundary251.pinned
#print axioms Boundary251.zero_of_failure
#print axioms Packet251.pinned
#print axioms Growing251.top_bit
#print axioms ResidueLower.prime_band
#print axioms Hybrid251.pinned
#print axioms WordCore251.pinned_of_zero
end Audit251
