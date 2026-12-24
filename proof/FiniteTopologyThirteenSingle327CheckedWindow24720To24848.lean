module

public import FiniteTopologyThirteenSingle327Gate24720To24848

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_24720_24848 : ((third.drop 6720).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_24720_24848]

  simp only [residualRowsWindow24720, List.all_cons, List.all_nil, Bool.true_and]

#print axioms checked_window_24720_24848

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
