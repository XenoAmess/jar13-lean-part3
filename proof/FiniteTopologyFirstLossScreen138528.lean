module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label138528 : Rows := [2816, 3888, 4032, 4080, 2816, 2816, 3072, 3072, 0, 0, 0, 0]
def links138528 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced138528 : accepted label138528 links138528 = true := by decide +kernel
#print axioms reduced138528

end FiniteTopology.FirstLossMasks.Listed