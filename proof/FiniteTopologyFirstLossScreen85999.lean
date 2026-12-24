module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label85999 : Rows := [3840, 3840, 4000, 4032, 3808, 2560, 3072, 3584, 0, 0, 0, 0]
def links85999 : List (Nat × Nat) := [(319, 0), (351, 0)]

theorem reduced85999 : accepted label85999 links85999 = true := by decide +kernel
#print axioms reduced85999

end FiniteTopology.FirstLossMasks.Listed