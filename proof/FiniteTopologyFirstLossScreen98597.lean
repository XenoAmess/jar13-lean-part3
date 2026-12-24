module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label98597 : Rows := [2304, 3584, 4064, 4064, 4064, 3840, 3840, 3840, 0, 0, 0, 0]
def links98597 : List (Nat × Nat) := [(0, 3843)]

theorem reduced98597 : accepted label98597 links98597 = true := by decide +kernel
#print axioms reduced98597

end FiniteTopology.FirstLossMasks.Listed