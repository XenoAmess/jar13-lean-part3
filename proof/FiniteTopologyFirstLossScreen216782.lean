module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216782 : Rows := [2304, 4032, 4064, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links216782 : List (Nat × Nat) := [(0, 3873), (0, 3905), (0, 3969)]

theorem reduced216782 : accepted label216782 links216782 = true := by decide +kernel
#print axioms reduced216782

end FiniteTopology.FirstLossMasks.Listed