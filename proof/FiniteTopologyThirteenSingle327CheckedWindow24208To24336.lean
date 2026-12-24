module

public import FiniteTopologyThirteenSingle327Gate24208To24336

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_24208_24336 : ((third.drop 6208).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_24208_24336]

  simp only [residualRowsWindow24208, List.all_cons, List.all_nil, Bool.true_and]

#print axioms checked_window_24208_24336

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
