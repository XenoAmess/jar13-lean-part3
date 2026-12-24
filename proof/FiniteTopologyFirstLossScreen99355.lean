module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99355 : Rows := [2560, 3328, 4064, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links99355 : List (Nat × Nat) := [(0, 3843)]

theorem reduced99355 : accepted label99355 links99355 = true := by decide +kernel
#print axioms reduced99355

end FiniteTopology.FirstLossMasks.Listed