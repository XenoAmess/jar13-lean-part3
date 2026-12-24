module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99816 : Rows := [3328, 3840, 3808, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links99816 : List (Nat × Nat) := [(319, 0), (351, 0), (415, 0)]

theorem reduced99816 : accepted label99816 links99816 = true := by decide +kernel
#print axioms reduced99816

end FiniteTopology.FirstLossMasks.Listed