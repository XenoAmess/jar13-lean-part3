module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label84152 : Rows := [3584, 3840, 4000, 4032, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links84152 : List (Nat × Nat) := [(20, 3744), (124, 2560)]

theorem reduced84152 : accepted label84152 links84152 = true := by decide +kernel
#print axioms reduced84152

end FiniteTopology.FirstLossMasks.Listed