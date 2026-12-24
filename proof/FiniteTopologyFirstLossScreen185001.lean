module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label185001 : Rows := [2816, 3712, 4064, 4064, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links185001 : List (Nat × Nat) := [(0, 3969)]

theorem reduced185001 : accepted label185001 links185001 = true := by decide +kernel
#print axioms reduced185001

end FiniteTopology.FirstLossMasks.Listed