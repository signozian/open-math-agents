import PrimeArc

/-! Check the conditional two-window criterion against the declaration used by Left to Solve. -/

theorem RareWindowAudit.exact_target (occurs : PrimeArc.OppositeWindows) :
    type_of% @Erdos251.erdos_251 :=
  PrimeArc.pinned_irrational_of_opposite occurs

#print axioms RareWindowAudit.exact_target
