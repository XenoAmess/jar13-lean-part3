module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label150235 : Rows := [3840, 3904, 3968, 4064, 4064, 1792, 2304, 3584, 0, 0, 0, 0]
def links150235 : List (Nat × Nat) := [(24, 3936), (24, 4032)]

theorem reduced150235 : accepted label150235 links150235 = true := by decide +kernel
#print axioms reduced150235

end FiniteTopology.FirstLossMasks.Listed