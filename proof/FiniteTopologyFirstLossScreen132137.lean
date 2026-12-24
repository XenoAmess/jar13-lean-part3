module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label132137 : Rows := [1280, 3872, 4032, 4032, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links132137 : List (Nat × Nat) := [(0, 3361), (0, 3905), (0, 3969)]

theorem reduced132137 : accepted label132137 links132137 = true := by decide +kernel
#print axioms reduced132137

end FiniteTopology.FirstLossMasks.Listed