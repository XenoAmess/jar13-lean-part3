module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label84534 : Rows := [3840, 3840, 3744, 4032, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links84534 : List (Nat × Nat) := [(0, 4084), (20, 3744), (24, 3776), (319, 0)]

theorem reduced84534 : accepted label84534 links84534 = true := by decide +kernel
#print axioms reduced84534

end FiniteTopology.FirstLossMasks.Listed