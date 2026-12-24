module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label94396 : Rows := [3328, 3840, 3776, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links94396 : List (Nat × Nat) := [(315, 0), (351, 0), (415, 0)]

theorem reduced94396 : accepted label94396 links94396 = true := by decide +kernel
#print axioms reduced94396

end FiniteTopology.FirstLossMasks.Listed