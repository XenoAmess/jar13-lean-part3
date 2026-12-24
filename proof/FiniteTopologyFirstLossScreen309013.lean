module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label309013 : Rows := [3968, 3808, 4064, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links309013 : List (Nat × Nat) := [(0, 4067)]

theorem reduced309013 : accepted label309013 links309013 = true := by decide +kernel
#print axioms reduced309013

end FiniteTopology.FirstLossMasks.Listed