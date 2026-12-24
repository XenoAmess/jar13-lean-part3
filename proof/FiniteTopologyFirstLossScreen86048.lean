module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label86048 : Rows := [3840, 3840, 4000, 4032, 3808, 1536, 2560, 3072, 0, 0, 0, 0]
def links86048 : List (Nat × Nat) := [(0, 4084), (0, 4088), (20, 3744), (24, 3776), (319, 0), (351, 0)]

theorem reduced86048 : accepted label86048 links86048 = true := by decide +kernel
#print axioms reduced86048

end FiniteTopology.FirstLossMasks.Listed