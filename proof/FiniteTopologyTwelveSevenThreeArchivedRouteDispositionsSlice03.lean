module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice03
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice03EntryChunk00_checked :
    Slice03EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice03_dispositions :
    Slice03Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice03Routes, List.all_append, Slice03EntryChunk00_checked, Bool.true_and]

#print axioms Slice03_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
