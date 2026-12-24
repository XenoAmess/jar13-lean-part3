module

public import FiniteTopologyThirteenSingle327Gate23696To23824

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_23696_23824 : ((third.drop 5696).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_23696_23824]

  simp only [residualRowsWindow23696, List.all_cons, List.all_nil, Bool.true_and]

#print axioms checked_window_23696_23824

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
