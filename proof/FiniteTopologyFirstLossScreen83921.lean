module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label83921 : Rows := [1792, 3840, 4000, 4032, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links83921 : List (Nat × Nat) := [(0, 3873), (0, 3969), (20, 3744), (124, 2560)]

theorem reduced83921 : accepted label83921 links83921 = true := by decide +kernel
#print axioms reduced83921

end FiniteTopology.FirstLossMasks.Listed