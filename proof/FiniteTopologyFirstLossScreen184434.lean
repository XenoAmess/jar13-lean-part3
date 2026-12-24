module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label184434 : Rows := [2816, 3968, 4064, 4064, 4064, 3840, 3840, 3072, 0, 0, 0, 0]
def links184434 : List (Nat × Nat) := [(0, 3969)]

theorem reduced184434 : accepted label184434 links184434 = true := by decide +kernel
#print axioms reduced184434

end FiniteTopology.FirstLossMasks.Listed