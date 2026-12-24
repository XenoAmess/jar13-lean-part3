module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label4661 : Rows := [3584, 3584, 3776, 3904, 3968, 4032, 3584, 3584, 3584, 0, 0, 0]
def links4661 : List (Nat × Nat) := [(0, 4044), (0, 4052), (0, 4056)]

theorem reduced4661 : accepted label4661 links4661 = true := by decide +kernel
#print axioms reduced4661

end FiniteTopology.FirstLossMasks.Listed