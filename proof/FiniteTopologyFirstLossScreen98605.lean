module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label98605 : Rows := [2304, 3840, 4064, 4064, 4064, 3584, 3840, 3840, 0, 0, 0, 0]
def links98605 : List (Nat × Nat) := [(0, 3873)]

theorem reduced98605 : accepted label98605 links98605 = true := by decide +kernel
#print axioms reduced98605

end FiniteTopology.FirstLossMasks.Listed