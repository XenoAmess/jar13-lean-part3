module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label214966 : Rows := [3584, 4032, 4032, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links214966 : List (Nat × Nat) := [(318, 0)]

theorem reduced214966 : accepted label214966 links214966 = true := by decide +kernel
#print axioms reduced214966

end FiniteTopology.FirstLossMasks.Listed