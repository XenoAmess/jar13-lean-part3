module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice01
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice01EntryChunk00_checked :
    Slice01EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice01EntryChunk01_checked :
    Slice01EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice01EntryChunk02_checked :
    Slice01EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice01EntryChunk03_checked :
    Slice01EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice01_dispositions :
    Slice01Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice01Routes, List.all_append, Slice01EntryChunk00_checked, Slice01EntryChunk01_checked, Slice01EntryChunk02_checked, Slice01EntryChunk03_checked, Bool.true_and]

#print axioms Slice01_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
