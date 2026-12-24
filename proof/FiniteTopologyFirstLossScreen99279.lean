module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99279 : Rows := [2304, 3328, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links99279 : List (Nat × Nat) := [(0, 3361), (0, 3905), (0, 3969)]

theorem reduced99279 : accepted label99279 links99279 = true := by decide +kernel
#print axioms reduced99279

end FiniteTopology.FirstLossMasks.Listed