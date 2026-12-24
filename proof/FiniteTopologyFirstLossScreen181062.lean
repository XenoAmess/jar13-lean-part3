module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label181062 : Rows := [3840, 3968, 3776, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links181062 : List (Nat × Nat) := [(0, 4038)]

theorem reduced181062 : accepted label181062 links181062 = true := by decide +kernel
#print axioms reduced181062

end FiniteTopology.FirstLossMasks.Listed