module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label185098 : Rows := [3840, 3456, 3808, 4064, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links185098 : List (Nat × Nat) := [(0, 4070)]

theorem reduced185098 : accepted label185098 links185098 = true := by decide +kernel
#print axioms reduced185098

end FiniteTopology.FirstLossMasks.Listed