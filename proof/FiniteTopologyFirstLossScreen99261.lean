module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99261 : Rows := [2304, 3328, 4064, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links99261 : List (Nat × Nat) := [(0, 3873), (0, 3905), (0, 3969)]

theorem reduced99261 : accepted label99261 links99261 = true := by decide +kernel
#print axioms reduced99261

end FiniteTopology.FirstLossMasks.Listed