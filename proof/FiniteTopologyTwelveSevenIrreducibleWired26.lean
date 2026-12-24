module

public import FiniteTopologyTwelveSevenIrreducibleRouteTransfer
public import FiniteTopologyTwelveSevenThreeArchivedRouteCompletePinnedSlice26

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
open IrreducibleRoutes

def matched26 : List Slot := []

theorem matched26_checked : fitted Slice26Routes matched26 = true := by
  decide +kernel

theorem matched26_covers : Covers Slice26Parents := by
  have coverage : checkRegrowthRoster Slice26Parents Slice26Routes = true := by
    simp only [Slice26Parents, checkRegrowthRoster_append, Slice26ParentChunk00_coverage, Slice26ParentChunk01_coverage, Bool.true_and]
  intro parent listed mark ins generated
  exact covers_of_fitted coverage Slice26_dispositions matched26_checked listed generated

#print axioms matched26_checked
#print axioms matched26_covers
end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
