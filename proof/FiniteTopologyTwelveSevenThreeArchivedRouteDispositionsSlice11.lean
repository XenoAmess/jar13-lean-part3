module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice11
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice11EntryChunk00_checked :
    Slice11EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice11EntryChunk01_checked :
    Slice11EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice11EntryChunk02_checked :
    Slice11EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice11EntryChunk03_checked :
    Slice11EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice11EntryChunk04_checked :
    Slice11EntryChunk04.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice11EntryChunk05_checked :
    Slice11EntryChunk05.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice11_dispositions :
    Slice11Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice11Routes, List.all_append, Slice11EntryChunk00_checked, Slice11EntryChunk01_checked, Slice11EntryChunk02_checked, Slice11EntryChunk03_checked, Slice11EntryChunk04_checked, Slice11EntryChunk05_checked, Bool.true_and]

#print axioms Slice11_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
