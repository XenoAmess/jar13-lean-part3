module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice17
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice17EntryChunk00_checked :
    Slice17EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice17EntryChunk01_checked :
    Slice17EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice17EntryChunk02_checked :
    Slice17EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice17EntryChunk03_checked :
    Slice17EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice17EntryChunk04_checked :
    Slice17EntryChunk04.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice17EntryChunk05_checked :
    Slice17EntryChunk05.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice17EntryChunk06_checked :
    Slice17EntryChunk06.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice17EntryChunk07_checked :
    Slice17EntryChunk07.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice17_dispositions :
    Slice17Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice17Routes, List.all_append, Slice17EntryChunk00_checked, Slice17EntryChunk01_checked, Slice17EntryChunk02_checked, Slice17EntryChunk03_checked, Slice17EntryChunk04_checked, Slice17EntryChunk05_checked, Slice17EntryChunk06_checked, Slice17EntryChunk07_checked, Bool.true_and]

#print axioms Slice17_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
