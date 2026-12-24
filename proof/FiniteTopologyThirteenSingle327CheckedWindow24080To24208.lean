module

public import FiniteTopologyThirteenSingle327Gate24080To24208

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_24080_24208 : ((third.drop 6080).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_24080_24208]

  simp only [residualRowsWindow24080, List.all_cons, List.all_nil, Bool.true_and]

#print axioms checked_window_24080_24208

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
