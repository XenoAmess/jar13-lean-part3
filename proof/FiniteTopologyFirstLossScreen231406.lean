module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231406 : Rows := [2304, 4064, 4064, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links231406 : List (Nat × Nat) := [(0, 3873), (0, 3905), (0, 3969)]

theorem reduced231406 : accepted label231406 links231406 = true := by decide +kernel
#print axioms reduced231406

end FiniteTopology.FirstLossMasks.Listed