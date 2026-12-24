module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label86264 : Rows := [3584, 3840, 4000, 4032, 3808, 3072, 3584, 3584, 0, 0, 0, 0]
def links86264 : List (Nat × Nat) := [(124, 3072), (318, 0), (350, 0)]

theorem reduced86264 : accepted label86264 links86264 = true := by decide +kernel
#print axioms reduced86264

end FiniteTopology.FirstLossMasks.Listed