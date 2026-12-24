module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216796 : Rows := [2304, 4032, 4064, 4064, 4064, 3584, 3072, 3584, 0, 0, 0, 0]
def links216796 : List (Nat × Nat) := [(0, 3393), (0, 3873), (0, 3969)]

theorem reduced216796 : accepted label216796 links216796 = true := by decide +kernel
#print axioms reduced216796

end FiniteTopology.FirstLossMasks.Listed