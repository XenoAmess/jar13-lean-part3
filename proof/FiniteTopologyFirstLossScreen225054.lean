module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label225054 : Rows := [2816, 4032, 4080, 4080, 3968, 3968, 3072, 3072, 0, 0, 0, 0]
def links225054 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced225054 : accepted label225054 links225054 = true := by decide +kernel
#print axioms reduced225054

end FiniteTopology.FirstLossMasks.Listed