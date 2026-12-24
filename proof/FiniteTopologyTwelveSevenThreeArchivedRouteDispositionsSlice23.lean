module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice23
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

private theorem Slice23EntryChunk00_checked :
    Slice23EntryChunk00.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  decide +kernel

theorem Slice23_dispositions :
    Slice23Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := by
  simp only [Slice23Routes, List.all_append, Slice23EntryChunk00_checked, Bool.true_and]

#print axioms Slice23_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
