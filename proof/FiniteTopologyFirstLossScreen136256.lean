module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label136256 : Rows := [3840, 3872, 4032, 3808, 3808, 3072, 3584, 3584, 0, 0, 0, 0]
def links136256 : List (Nat × Nat) := [(319, 0), (351, 0), (415, 0)]

theorem reduced136256 : accepted label136256 links136256 = true := by decide +kernel
#print axioms reduced136256

end FiniteTopology.FirstLossMasks.Listed