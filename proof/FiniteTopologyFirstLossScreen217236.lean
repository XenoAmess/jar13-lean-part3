module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label217236 : Rows := [3840, 4032, 3808, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links217236 : List (Nat × Nat) := [(319, 0)]

theorem reduced217236 : accepted label217236 links217236 = true := by decide +kernel
#print axioms reduced217236

end FiniteTopology.FirstLossMasks.Listed