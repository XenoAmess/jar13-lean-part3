module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216785 : Rows := [768, 4032, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links216785 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced216785 : accepted label216785 links216785 = true := by decide +kernel
#print axioms reduced216785

end FiniteTopology.FirstLossMasks.Listed