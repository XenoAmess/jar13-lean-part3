module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label71624 : Rows := [3328, 3840, 3968, 4064, 4064, 2304, 3840, 3584, 0, 0, 0, 0]
def links71624 : List (Nat × Nat) := [(24, 4000)]

theorem reduced71624 : accepted label71624 links71624 = true := by decide +kernel
#print axioms reduced71624

end FiniteTopology.FirstLossMasks.Listed