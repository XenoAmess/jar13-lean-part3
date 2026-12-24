module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label185061 : Rows := [3840, 3968, 3808, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links185061 : List (Nat × Nat) := [(0, 4070)]

theorem reduced185061 : accepted label185061 links185061 = true := by decide +kernel
#print axioms reduced185061

end FiniteTopology.FirstLossMasks.Listed