module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label84455 : Rows := [2816, 3840, 3744, 4032, 4064, 3584, 3072, 3584, 0, 0, 0, 0]
def links84455 : List (Nat × Nat) := [(0, 3905), (0, 4076), (124, 3072), (319, 0)]

theorem reduced84455 : accepted label84455 links84455 = true := by decide +kernel
#print axioms reduced84455

end FiniteTopology.FirstLossMasks.Listed