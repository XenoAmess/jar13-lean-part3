module

public import FiniteTopologyR865ExceptionalTenOriginalMarkedSample12At0129
public import FiniteTopologyR865CensusExtractMembership

public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts

open ThirteenExceptionalTenCoreMarkCheck ThirteenExceptionalTenCorePadding

theorem originalRows2MarkedIndices0129To0130 (row : Rows) (idx : Nat)
    (valid : idx < rows2.size) (same : rows2[idx]'valid = row)
    (low : 129 ≤ idx) (high : idx < 130) :
    markedCutCheck 12 (Route.keys routes) row = true := by
  have equal : idx = 129 := by omega
  subst idx
  exact same ▸ originalMarkedSample12At0129

#print axioms originalRows2MarkedIndices0129To0130

end FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts
