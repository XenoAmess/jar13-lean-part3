module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice00
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice00EntryChunk00_checked :
    Slice00EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice00EntryChunk01_checked :
    Slice00EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice00EntryChunk02_checked :
    Slice00EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice00_dispositions :
    Slice00Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice00Routes, List.all_append, Slice00EntryChunk00_checked, Slice00EntryChunk01_checked, Slice00EntryChunk02_checked, Bool.true_and]

#print axioms Slice00_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
