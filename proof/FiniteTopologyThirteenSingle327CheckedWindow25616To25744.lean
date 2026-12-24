module

public import FiniteTopologyThirteenSingle327Gate25616To25744

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_25616_25744 : ((third.drop 7616).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_25616_25744]

  simp only [residualRowsWindow25616, List.all_cons, List.all_nil, Bool.true_and]

#print axioms checked_window_25616_25744

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
