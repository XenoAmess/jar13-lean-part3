module

public import FiniteTopologyThirteenSingle327Gate24848To24976

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_24848_24976 : ((third.drop 6848).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_24848_24976]

  simp only [residualRowsWindow24848, List.all_cons, List.all_nil, Bool.true_and]

#print axioms checked_window_24848_24976

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
