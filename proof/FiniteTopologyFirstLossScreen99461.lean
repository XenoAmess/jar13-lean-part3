module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99461 : Rows := [2560, 3584, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links99461 : List (Nat × Nat) := [(0, 3617)]

theorem reduced99461 : accepted label99461 links99461 = true := by decide +kernel
#print axioms reduced99461

end FiniteTopology.FirstLossMasks.Listed