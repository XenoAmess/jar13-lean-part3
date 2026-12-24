module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label184436 : Rows := [3840, 3968, 4064, 4064, 4064, 2816, 3840, 3072, 0, 0, 0, 0]
def links184436 : List (Nat × Nat) := [(12, 4000), (20, 4000), (24, 4000), (28, 4000)]

theorem reduced184436 : accepted label184436 links184436 = true := by decide +kernel
#print axioms reduced184436

end FiniteTopology.FirstLossMasks.Listed