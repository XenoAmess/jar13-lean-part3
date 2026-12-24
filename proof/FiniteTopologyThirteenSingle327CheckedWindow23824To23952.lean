module

public import FiniteTopologyThirteenSingle327Gate23824To23952

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_23824_23952 : ((third.drop 5824).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_23824_23952]

  simp only [residualRowsWindow23824, List.all_cons, List.all_nil, Bool.true_and]

#print axioms checked_window_23824_23952

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
