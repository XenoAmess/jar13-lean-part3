module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label181435 : Rows := [3840, 3968, 4032, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links181435 : List (Nat × Nat) := [(0, 4074), (319, 0)]

theorem reduced181435 : accepted label181435 links181435 = true := by decide +kernel
#print axioms reduced181435

end FiniteTopology.FirstLossMasks.Listed