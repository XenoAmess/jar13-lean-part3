module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label181438 : Rows := [3840, 3968, 4032, 3808, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links181438 : List (Nat × Nat) := [(0, 4074), (319, 0)]

theorem reduced181438 : accepted label181438 links181438 = true := by decide +kernel
#print axioms reduced181438

end FiniteTopology.FirstLossMasks.Listed