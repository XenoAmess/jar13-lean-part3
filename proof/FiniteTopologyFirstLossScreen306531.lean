module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label306531 : Rows := [3968, 4032, 4032, 4064, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links306531 : List (Nat × Nat) := [(24, 3744)]

theorem reduced306531 : accepted label306531 links306531 = true := by decide +kernel
#print axioms reduced306531

end FiniteTopology.FirstLossMasks.Listed