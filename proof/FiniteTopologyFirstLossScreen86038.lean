module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label86038 : Rows := [3840, 3840, 4000, 4032, 3808, 2560, 3584, 3072, 0, 0, 0, 0]
def links86038 : List (Nat × Nat) := [(0, 4084), (20, 3744), (124, 2560), (319, 0), (351, 0)]

theorem reduced86038 : accepted label86038 links86038 = true := by decide +kernel
#print axioms reduced86038

end FiniteTopology.FirstLossMasks.Listed