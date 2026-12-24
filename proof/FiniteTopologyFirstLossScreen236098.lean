module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label236098 : Rows := [3856, 3856, 4064, 4064, 2816, 3072, 3840, 3840, 0, 0, 0, 0]
def links236098 : List (Nat × Nat) := [(0, 3888)]

theorem reduced236098 : accepted label236098 links236098 = true := by decide +kernel
#print axioms reduced236098

end FiniteTopology.FirstLossMasks.Listed