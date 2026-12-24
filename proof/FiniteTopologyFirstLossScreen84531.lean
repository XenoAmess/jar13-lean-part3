module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label84531 : Rows := [3840, 3840, 3744, 4032, 4064, 3584, 2560, 3072, 0, 0, 0, 0]
def links84531 : List (Nat × Nat) := [(24, 3776), (124, 2560), (319, 0)]

theorem reduced84531 : accepted label84531 links84531 = true := by decide +kernel
#print axioms reduced84531

end FiniteTopology.FirstLossMasks.Listed