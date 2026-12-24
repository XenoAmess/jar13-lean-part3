module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice24
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice24EntryChunk00_checked :
    Slice24EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice24EntryChunk01_checked :
    Slice24EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice24_dispositions :
    Slice24Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice24Routes, List.all_append, Slice24EntryChunk00_checked, Slice24EntryChunk01_checked, Bool.true_and]

#print axioms Slice24_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
