module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label249627 : Rows := [3856, 4048, 4064, 4064, 2304, 3584, 3584, 3584, 0, 0, 0, 0]
def links249627 : List (Nat × Nat) := [(0, 3888)]

theorem reduced249627 : accepted label249627 links249627 = true := by decide +kernel
#print axioms reduced249627

end FiniteTopology.FirstLossMasks.Listed