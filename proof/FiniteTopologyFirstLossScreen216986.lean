module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216986 : Rows := [2816, 4032, 3808, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links216986 : List (Nat × Nat) := [(0, 3873)]

theorem reduced216986 : accepted label216986 links216986 = true := by decide +kernel
#print axioms reduced216986

end FiniteTopology.FirstLossMasks.Listed