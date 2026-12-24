module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice12
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice12EntryChunk00_checked :
    Slice12EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice12EntryChunk01_checked :
    Slice12EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice12EntryChunk02_checked :
    Slice12EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice12EntryChunk03_checked :
    Slice12EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice12EntryChunk04_checked :
    Slice12EntryChunk04.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice12EntryChunk05_checked :
    Slice12EntryChunk05.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice12EntryChunk06_checked :
    Slice12EntryChunk06.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice12_dispositions :
    Slice12Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice12Routes, List.all_append, Slice12EntryChunk00_checked, Slice12EntryChunk01_checked, Slice12EntryChunk02_checked, Slice12EntryChunk03_checked, Slice12EntryChunk04_checked, Slice12EntryChunk05_checked, Slice12EntryChunk06_checked, Bool.true_and]

#print axioms Slice12_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
