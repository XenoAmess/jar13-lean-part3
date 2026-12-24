module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice16
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice16EntryChunk00_checked :
    Slice16EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice16EntryChunk01_checked :
    Slice16EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice16EntryChunk02_checked :
    Slice16EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice16EntryChunk03_checked :
    Slice16EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice16EntryChunk04_checked :
    Slice16EntryChunk04.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice16EntryChunk05_checked :
    Slice16EntryChunk05.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice16_dispositions :
    Slice16Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice16Routes, List.all_append, Slice16EntryChunk00_checked, Slice16EntryChunk01_checked, Slice16EntryChunk02_checked, Slice16EntryChunk03_checked, Slice16EntryChunk04_checked, Slice16EntryChunk05_checked, Bool.true_and]

#print axioms Slice16_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
