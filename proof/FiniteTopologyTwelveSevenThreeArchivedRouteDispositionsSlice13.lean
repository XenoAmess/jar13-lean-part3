module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice13
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice13EntryChunk00_checked :
    Slice13EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice13EntryChunk01_checked :
    Slice13EntryChunk01.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice13EntryChunk02_checked :
    Slice13EntryChunk02.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice13EntryChunk03_checked :
    Slice13EntryChunk03.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice13EntryChunk04_checked :
    Slice13EntryChunk04.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

private theorem Slice13EntryChunk05_checked :
    Slice13EntryChunk05.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice13_dispositions :
    Slice13Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice13Routes, List.all_append, Slice13EntryChunk00_checked, Slice13EntryChunk01_checked, Slice13EntryChunk02_checked, Slice13EntryChunk03_checked, Slice13EntryChunk04_checked, Slice13EntryChunk05_checked, Bool.true_and]

#print axioms Slice13_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
