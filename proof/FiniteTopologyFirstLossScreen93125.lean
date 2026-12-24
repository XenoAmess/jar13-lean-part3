module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label93125 : Rows := [2304, 3840, 3776, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links93125 : List (Nat × Nat) := [(0, 3873), (0, 3905), (0, 3969), (0, 4037)]

theorem reduced93125 : accepted label93125 links93125 = true := by decide +kernel
#print axioms reduced93125

end FiniteTopology.FirstLossMasks.Listed