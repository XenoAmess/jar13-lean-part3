module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99365 : Rows := [2560, 2816, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links99365 : List (Nat × Nat) := [(0, 3617), (0, 3874)]

theorem reduced99365 : accepted label99365 links99365 = true := by decide +kernel
#print axioms reduced99365

end FiniteTopology.FirstLossMasks.Listed