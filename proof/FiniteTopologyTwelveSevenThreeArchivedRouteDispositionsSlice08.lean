module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice08
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice08EntryChunk00_checked :
    Slice08EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice08EntryChunk01_checked :
    Slice08EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice08EntryChunk02_checked :
    Slice08EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice08EntryChunk03_checked :
    Slice08EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice08EntryChunk04_checked :
    Slice08EntryChunk04.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice08_dispositions :
    Slice08Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice08Routes, List.all_append, Slice08EntryChunk00_checked, Slice08EntryChunk01_checked, Slice08EntryChunk02_checked, Slice08EntryChunk03_checked, Slice08EntryChunk04_checked, Bool.true_and]

#print axioms Slice08_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
