module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label150328 : Rows := [3840, 2880, 3968, 4064, 4064, 3840, 768, 3072, 0, 0, 0, 0]
def links150328 : List (Nat × Nat) := [(0, 4034)]

theorem reduced150328 : accepted label150328 links150328 = true := by decide +kernel
#print axioms reduced150328

end FiniteTopology.FirstLossMasks.Listed