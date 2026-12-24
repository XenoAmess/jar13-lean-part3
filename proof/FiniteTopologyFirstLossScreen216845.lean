module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216845 : Rows := [2560, 4032, 4064, 4064, 4064, 3584, 3072, 3584, 0, 0, 0, 0]
def links216845 : List (Nat × Nat) := [(0, 3649)]

theorem reduced216845 : accepted label216845 links216845 = true := by decide +kernel
#print axioms reduced216845

end FiniteTopology.FirstLossMasks.Listed