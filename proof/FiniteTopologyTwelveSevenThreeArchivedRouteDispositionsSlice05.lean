module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice05
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice05EntryChunk00_checked :
    Slice05EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice05EntryChunk01_checked :
    Slice05EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice05_dispositions :
    Slice05Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice05Routes, List.all_append, Slice05EntryChunk00_checked, Slice05EntryChunk01_checked, Bool.true_and]

#print axioms Slice05_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
