module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice09
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice09EntryChunk00_checked :
    Slice09EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice09EntryChunk01_checked :
    Slice09EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice09EntryChunk02_checked :
    Slice09EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice09EntryChunk03_checked :
    Slice09EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice09EntryChunk04_checked :
    Slice09EntryChunk04.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice09EntryChunk05_checked :
    Slice09EntryChunk05.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice09_dispositions :
    Slice09Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice09Routes, List.all_append, Slice09EntryChunk00_checked, Slice09EntryChunk01_checked, Slice09EntryChunk02_checked, Slice09EntryChunk03_checked, Slice09EntryChunk04_checked, Slice09EntryChunk05_checked, Bool.true_and]

#print axioms Slice09_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
