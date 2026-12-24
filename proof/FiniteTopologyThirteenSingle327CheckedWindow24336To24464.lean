module

public import FiniteTopologyThirteenSingle327Gate24336To24464

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_24336_24464 : ((third.drop 6336).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_24336_24464]

  simp only [residualRowsWindow24336, List.all_cons, List.all_nil, Bool.true_and]

#print axioms checked_window_24336_24464

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
