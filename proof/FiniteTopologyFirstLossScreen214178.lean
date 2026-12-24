module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label214178 : Rows := [3584, 4032, 4032, 4064, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links214178 : List (Nat × Nat) := [(0, 3873), (24, 3936), (24, 4000)]

theorem reduced214178 : accepted label214178 links214178 = true := by decide +kernel
#print axioms reduced214178

end FiniteTopology.FirstLossMasks.Listed