module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label214495 : Rows := [1792, 4032, 4032, 4064, 4064, 2560, 3072, 3584, 0, 0, 0, 0]
def links214495 : List (Nat × Nat) := [(0, 3873), (0, 3905), (24, 3680)]

theorem reduced214495 : accepted label214495 links214495 = true := by decide +kernel
#print axioms reduced214495

end FiniteTopology.FirstLossMasks.Listed