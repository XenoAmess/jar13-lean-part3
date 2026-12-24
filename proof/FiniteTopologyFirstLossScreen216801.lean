module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216801 : Rows := [2816, 4032, 4064, 4064, 4064, 3072, 3072, 3584, 0, 0, 0, 0]
def links216801 : List (Nat × Nat) := [(0, 3873), (0, 3905), (1791, 0)]

theorem reduced216801 : accepted label216801 links216801 = true := by decide +kernel
#print axioms reduced216801

end FiniteTopology.FirstLossMasks.Listed