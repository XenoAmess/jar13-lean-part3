module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label71615 : Rows := [1792, 3840, 3968, 4064, 4064, 2304, 3840, 3584, 0, 0, 0, 0]
def links71615 : List (Nat × Nat) := [(0, 3873), (24, 4000)]

theorem reduced71615 : accepted label71615 links71615 = true := by decide +kernel
#print axioms reduced71615

end FiniteTopology.FirstLossMasks.Listed