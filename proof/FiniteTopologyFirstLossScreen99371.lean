module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99371 : Rows := [2560, 3328, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links99371 : List (Nat × Nat) := [(0, 3617), (0, 3843)]

theorem reduced99371 : accepted label99371 links99371 = true := by decide +kernel
#print axioms reduced99371

end FiniteTopology.FirstLossMasks.Listed