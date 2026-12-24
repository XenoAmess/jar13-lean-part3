module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice04
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice04EntryChunk00_checked :
    Slice04EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice04_dispositions :
    Slice04Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice04Routes, List.all_append, Slice04EntryChunk00_checked, Bool.true_and]

#print axioms Slice04_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
