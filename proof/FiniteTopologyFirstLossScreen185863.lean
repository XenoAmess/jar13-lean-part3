module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label185863 : Rows := [3584, 3456, 4064, 4064, 4064, 3584, 3712, 3072, 0, 0, 0, 0]
def links185863 : List (Nat × Nat) := [(0, 4034), (767, 0)]

theorem reduced185863 : accepted label185863 links185863 = true := by decide +kernel
#print axioms reduced185863

end FiniteTopology.FirstLossMasks.Listed