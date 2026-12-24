module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label150233 : Rows := [3840, 3904, 3968, 4064, 4064, 3840, 2304, 3584, 0, 0, 0, 0]
def links150233 : List (Nat × Nat) := [(24, 4032)]

theorem reduced150233 : accepted label150233 links150233 = true := by decide +kernel
#print axioms reduced150233

end FiniteTopology.FirstLossMasks.Listed