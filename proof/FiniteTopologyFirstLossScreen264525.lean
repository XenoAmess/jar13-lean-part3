module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label264525 : Rows := [3872, 4000, 4032, 4032, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links264525 : List (Nat × Nat) := [(0, 4082), (18, 4000)]

theorem reduced264525 : accepted label264525 links264525 = true := by decide +kernel
#print axioms reduced264525

end FiniteTopology.FirstLossMasks.Listed