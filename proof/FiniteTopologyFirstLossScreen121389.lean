module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label121389 : Rows := [3584, 3872, 3968, 4032, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links121389 : List (Nat × Nat) := [(0, 3873)]

theorem reduced121389 : accepted label121389 links121389 = true := by decide +kernel
#print axioms reduced121389

end FiniteTopology.FirstLossMasks.Listed