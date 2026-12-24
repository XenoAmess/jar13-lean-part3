module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216787 : Rows := [2304, 4032, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links216787 : List (Nat × Nat) := [(0, 3361), (0, 3905), (0, 3969)]

theorem reduced216787 : accepted label216787 links216787 = true := by decide +kernel
#print axioms reduced216787

end FiniteTopology.FirstLossMasks.Listed