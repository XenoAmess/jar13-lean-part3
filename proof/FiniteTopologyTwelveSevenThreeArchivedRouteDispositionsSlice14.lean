module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice14
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice14EntryChunk00_checked :
    Slice14EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice14EntryChunk01_checked :
    Slice14EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice14EntryChunk02_checked :
    Slice14EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice14EntryChunk03_checked :
    Slice14EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice14EntryChunk04_checked :
    Slice14EntryChunk04.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice14EntryChunk05_checked :
    Slice14EntryChunk05.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice14EntryChunk06_checked :
    Slice14EntryChunk06.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice14EntryChunk07_checked :
    Slice14EntryChunk07.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice14_dispositions :
    Slice14Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice14Routes, List.all_append, Slice14EntryChunk00_checked, Slice14EntryChunk01_checked, Slice14EntryChunk02_checked, Slice14EntryChunk03_checked, Slice14EntryChunk04_checked, Slice14EntryChunk05_checked, Slice14EntryChunk06_checked, Slice14EntryChunk07_checked, Bool.true_and]

#print axioms Slice14_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
