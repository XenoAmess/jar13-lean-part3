module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label184898 : Rows := [2304, 3968, 4064, 4064, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links184898 : List (Nat × Nat) := [(0, 3457), (0, 3873), (0, 3905)]

theorem reduced184898 : accepted label184898 links184898 = true := by decide +kernel
#print axioms reduced184898

end FiniteTopology.FirstLossMasks.Listed