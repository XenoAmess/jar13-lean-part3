module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label208232 : Rows := [3840, 3744, 4032, 4064, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links208232 : List (Nat × Nat) := [(0, 4074), (0, 4082), (10, 3744), (18, 3744), (24, 3744), (26, 3744)]

theorem reduced208232 : accepted label208232 links208232 = true := by decide +kernel
#print axioms reduced208232

end FiniteTopology.FirstLossMasks.Listed