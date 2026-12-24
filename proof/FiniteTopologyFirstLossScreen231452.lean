module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231452 : Rows := [2816, 3808, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links231452 : List (Nat × Nat) := [(0, 3873)]

theorem reduced231452 : accepted label231452 links231452 = true := by decide +kernel
#print axioms reduced231452

end FiniteTopology.FirstLossMasks.Listed