module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label179413 : Rows := [3840, 3968, 4032, 4064, 4064, 3840, 2816, 3072, 0, 0, 0, 0]
def links179413 : List (Nat × Nat) := [(0, 4076), (0, 4084), (12, 4032), (20, 4032), (24, 4032), (28, 4032)]

theorem reduced179413 : accepted label179413 links179413 = true := by decide +kernel
#print axioms reduced179413

end FiniteTopology.FirstLossMasks.Listed