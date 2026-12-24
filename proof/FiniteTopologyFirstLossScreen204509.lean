module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label204509 : Rows := [3584, 4000, 4032, 4032, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links204509 : List (Nat × Nat) := [(0, 3873), (0, 4082), (18, 4000)]

theorem reduced204509 : accepted label204509 links204509 = true := by decide +kernel
#print axioms reduced204509

end FiniteTopology.FirstLossMasks.Listed