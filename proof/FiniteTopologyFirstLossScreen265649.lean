module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label265649 : Rows := [3872, 4032, 4032, 4064, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links265649 : List (Nat × Nat) := [(24, 3936), (24, 4000)]

theorem reduced265649 : accepted label265649 links265649 = true := by decide +kernel
#print axioms reduced265649

end FiniteTopology.FirstLossMasks.Listed