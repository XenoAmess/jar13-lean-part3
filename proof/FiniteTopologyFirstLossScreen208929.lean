module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label208929 : Rows := [3840, 4000, 4032, 3808, 3808, 3584, 3584, 3584, 0, 0, 0, 0]
def links208929 : List (Nat × Nat) := [(319, 0), (351, 0)]

theorem reduced208929 : accepted label208929 links208929 = true := by decide +kernel
#print axioms reduced208929

end FiniteTopology.FirstLossMasks.Listed