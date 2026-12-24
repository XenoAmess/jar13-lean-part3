module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label173413 : Rows := [1792, 3968, 3968, 4064, 4064, 3072, 2560, 3072, 0, 0, 0, 0]
def links173413 : List (Nat × Nat) := [(0, 3873), (0, 3905), (0, 3969), (24, 3680), (24, 3776)]

theorem reduced173413 : accepted label173413 links173413 = true := by decide +kernel
#print axioms reduced173413

end FiniteTopology.FirstLossMasks.Listed