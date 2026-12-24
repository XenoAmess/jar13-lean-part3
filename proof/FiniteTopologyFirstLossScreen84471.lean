module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label84471 : Rows := [3328, 3840, 3744, 4032, 4064, 3584, 3072, 3584, 0, 0, 0, 0]
def links84471 : List (Nat × Nat) := [(0, 4076), (124, 3072), (319, 0)]

theorem reduced84471 : accepted label84471 links84471 = true := by decide +kernel
#print axioms reduced84471

end FiniteTopology.FirstLossMasks.Listed