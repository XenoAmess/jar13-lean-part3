module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice10
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice10EntryChunk00_checked :
    Slice10EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice10EntryChunk01_checked :
    Slice10EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice10_dispositions :
    Slice10Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice10Routes, List.all_append, Slice10EntryChunk00_checked, Slice10EntryChunk01_checked, Bool.true_and]

#print axioms Slice10_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
