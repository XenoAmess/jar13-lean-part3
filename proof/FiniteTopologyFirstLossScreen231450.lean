module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231450 : Rows := [2304, 3808, 4064, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links231450 : List (Nat × Nat) := [(0, 3873), (0, 3905), (0, 3969), (0, 4067)]

theorem reduced231450 : accepted label231450 links231450 = true := by decide +kernel
#print axioms reduced231450

end FiniteTopology.FirstLossMasks.Listed