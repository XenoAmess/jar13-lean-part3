module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99356 : Rows := [3584, 2304, 4064, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links99356 : List (Nat × Nat) := [(0, 3843), (0, 3874), (0, 3906), (0, 3970)]

theorem reduced99356 : accepted label99356 links99356 = true := by decide +kernel
#print axioms reduced99356

end FiniteTopology.FirstLossMasks.Listed