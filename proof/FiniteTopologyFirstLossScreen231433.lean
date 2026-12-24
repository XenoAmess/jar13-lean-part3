module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231433 : Rows := [2560, 4064, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links231433 : List (Nat × Nat) := [(0, 3617)]

theorem reduced231433 : accepted label231433 links231433 = true := by decide +kernel
#print axioms reduced231433

end FiniteTopology.FirstLossMasks.Listed