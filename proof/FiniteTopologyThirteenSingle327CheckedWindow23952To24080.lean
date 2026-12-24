module

public import FiniteTopologyThirteenSingle327Gate23952To24080

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_23952_24080 : ((third.drop 5952).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_23952_24080]

  simp only [residualRowsWindow23952, List.all_cons, List.all_nil, Bool.true_and]

#print axioms checked_window_23952_24080

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
