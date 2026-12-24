module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label135665 : Rows := [3840, 3360, 4032, 3808, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links135665 : List (Nat × Nat) := [(0, 4074)]

theorem reduced135665 : accepted label135665 links135665 = true := by decide +kernel
#print axioms reduced135665

end FiniteTopology.FirstLossMasks.Listed