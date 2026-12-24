module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216790 : Rows := [768, 4032, 4064, 4064, 4064, 3584, 3072, 3584, 0, 0, 0, 0]
def links216790 : List (Nat × Nat) := [(0, 3873), (0, 3969)]

theorem reduced216790 : accepted label216790 links216790 = true := by decide +kernel
#print axioms reduced216790

end FiniteTopology.FirstLossMasks.Listed