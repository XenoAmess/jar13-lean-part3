module

public import FiniteTopologyThirteenSingle327Gate22928To23056

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_22928_23056 : ((third.drop 4928).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_22928_23056]

  simp only [residualRowsWindow22928, List.all_cons, List.all_nil, Bool.true_and]

#print axioms checked_window_22928_23056

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
