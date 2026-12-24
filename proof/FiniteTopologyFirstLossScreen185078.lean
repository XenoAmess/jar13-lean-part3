module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label185078 : Rows := [2816, 3968, 3808, 4064, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links185078 : List (Nat × Nat) := [(0, 3969)]

theorem reduced185078 : accepted label185078 links185078 = true := by decide +kernel
#print axioms reduced185078

end FiniteTopology.FirstLossMasks.Listed