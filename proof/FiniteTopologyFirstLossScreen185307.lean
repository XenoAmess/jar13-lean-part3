module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label185307 : Rows := [3840, 3968, 3808, 3808, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links185307 : List (Nat × Nat) := [(319, 0), (351, 0)]

theorem reduced185307 : accepted label185307 links185307 = true := by decide +kernel
#print axioms reduced185307

end FiniteTopology.FirstLossMasks.Listed