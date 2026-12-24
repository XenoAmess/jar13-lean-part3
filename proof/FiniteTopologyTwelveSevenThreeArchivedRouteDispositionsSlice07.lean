module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice07
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice07EntryChunk00_checked :
    Slice07EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice07EntryChunk01_checked :
    Slice07EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice07EntryChunk02_checked :
    Slice07EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice07_dispositions :
    Slice07Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice07Routes, List.all_append, Slice07EntryChunk00_checked, Slice07EntryChunk01_checked, Slice07EntryChunk02_checked, Bool.true_and]

#print axioms Slice07_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
