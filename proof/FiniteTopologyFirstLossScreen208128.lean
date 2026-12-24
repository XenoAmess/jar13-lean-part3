module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label208128 : Rows := [3840, 4000, 4032, 4064, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links208128 : List (Nat × Nat) := [(10, 3744), (18, 3744), (24, 3744), (26, 3744)]

theorem reduced208128 : accepted label208128 links208128 = true := by decide +kernel
#print axioms reduced208128

end FiniteTopology.FirstLossMasks.Listed