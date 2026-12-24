module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice06
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice06EntryChunk00_checked :
    Slice06EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice06EntryChunk01_checked :
    Slice06EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice06EntryChunk02_checked :
    Slice06EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice06EntryChunk03_checked :
    Slice06EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice06_dispositions :
    Slice06Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice06Routes, List.all_append, Slice06EntryChunk00_checked, Slice06EntryChunk01_checked, Slice06EntryChunk02_checked, Slice06EntryChunk03_checked, Bool.true_and]

#print axioms Slice06_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
