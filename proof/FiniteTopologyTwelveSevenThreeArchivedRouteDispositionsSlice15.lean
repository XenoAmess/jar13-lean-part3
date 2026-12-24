module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice15
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice15EntryChunk00_checked :
    Slice15EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice15EntryChunk01_checked :
    Slice15EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice15EntryChunk02_checked :
    Slice15EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice15EntryChunk03_checked :
    Slice15EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice15EntryChunk04_checked :
    Slice15EntryChunk04.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice15EntryChunk05_checked :
    Slice15EntryChunk05.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice15_dispositions :
    Slice15Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice15Routes, List.all_append, Slice15EntryChunk00_checked, Slice15EntryChunk01_checked, Slice15EntryChunk02_checked, Slice15EntryChunk03_checked, Slice15EntryChunk04_checked, Slice15EntryChunk05_checked, Bool.true_and]

#print axioms Slice15_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
