module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label135657 : Rows := [3840, 3872, 4032, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links135657 : List (Nat × Nat) := [(0, 4074)]

theorem reduced135657 : accepted label135657 links135657 = true := by decide +kernel
#print axioms reduced135657

end FiniteTopology.FirstLossMasks.Listed