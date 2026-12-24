module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label222128 : Rows := [3840, 3776, 4080, 4080, 3840, 3968, 3584, 3584, 0, 0, 0, 0]
def links222128 : List (Nat × Nat) := [(0, 4066), (447, 0)]

theorem reduced222128 : accepted label222128 links222128 = true := by decide +kernel
#print axioms reduced222128

end FiniteTopology.FirstLossMasks.Listed