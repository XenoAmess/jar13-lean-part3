module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label208607 : Rows := [3840, 3744, 4032, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links208607 : List (Nat × Nat) := [(0, 4070), (319, 0)]

theorem reduced208607 : accepted label208607 links208607 = true := by decide +kernel
#print axioms reduced208607

end FiniteTopology.FirstLossMasks.Listed