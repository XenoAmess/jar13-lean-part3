module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99368 : Rows := [3072, 2816, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links99368 : List (Nat × Nat) := [(0, 3843), (0, 3874)]

theorem reduced99368 : accepted label99368 links99368 = true := by decide +kernel
#print axioms reduced99368

end FiniteTopology.FirstLossMasks.Listed