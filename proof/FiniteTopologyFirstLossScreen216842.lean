module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216842 : Rows := [2560, 4032, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links216842 : List (Nat × Nat) := [(0, 3617)]

theorem reduced216842 : accepted label216842 links216842 = true := by decide +kernel
#print axioms reduced216842

end FiniteTopology.FirstLossMasks.Listed