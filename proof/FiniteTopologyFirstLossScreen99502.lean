module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99502 : Rows := [2304, 3840, 3808, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links99502 : List (Nat × Nat) := [(0, 3873), (0, 3905), (0, 3969), (0, 4069)]

theorem reduced99502 : accepted label99502 links99502 = true := by decide +kernel
#print axioms reduced99502

end FiniteTopology.FirstLossMasks.Listed