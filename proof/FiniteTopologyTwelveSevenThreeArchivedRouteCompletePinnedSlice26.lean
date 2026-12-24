module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDispositionsSlice26
public import FiniteTopologyTwelveSevenThreeArchivedRouteCoverageSlice26PinnedChunk00
public import FiniteTopologyTwelveSevenThreeArchivedRouteCoverageSlice26PinnedChunk01

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice26_route_cases :
    ParentRouteCases Slice26Parents archivedDeniedTargetKeys.toList := by
  have coverage : checkRegrowthRoster Slice26Parents Slice26Routes = true := by
    simp only [Slice26Parents, checkRegrowthRoster_append, Slice26ParentChunk00_coverage, Slice26ParentChunk01_coverage, Bool.true_and]
  intro parent listed mark inserted generated source
  exact parentRouteCases_of_checked (parents := Slice26Parents) (entries := Slice26Routes)
    (targets := archivedDeniedTargetKeys) coverage Slice26_dispositions listed generated source

#print axioms Slice26_route_cases

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
