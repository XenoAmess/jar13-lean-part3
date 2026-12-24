module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label179850 : Rows := [3840, 3968, 4032, 4064, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links179850 : List (Nat × Nat) := [(24, 3936), (24, 4000)]

theorem reduced179850 : accepted label179850 links179850 = true := by decide +kernel
#print axioms reduced179850

end FiniteTopology.FirstLossMasks.Listed