module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label214504 : Rows := [2816, 4032, 4032, 4064, 4064, 3072, 3072, 3584, 0, 0, 0, 0]
def links214504 : List (Nat × Nat) := [(0, 3873), (0, 3905), (1791, 0)]

theorem reduced214504 : accepted label214504 links214504 = true := by decide +kernel
#print axioms reduced214504

end FiniteTopology.FirstLossMasks.Listed