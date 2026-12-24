module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label163038 : Rows := [3840, 3936, 4000, 4032, 4064, 3584, 3840, 3840, 0, 0, 0, 0]
def links163038 : List (Nat × Nat) := [(0, 4074), (0, 4076)]

theorem reduced163038 : accepted label163038 links163038 = true := by decide +kernel
#print axioms reduced163038

end FiniteTopology.FirstLossMasks.Listed