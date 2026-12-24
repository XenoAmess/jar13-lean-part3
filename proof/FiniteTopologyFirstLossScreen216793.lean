module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216793 : Rows := [2816, 4032, 4064, 4064, 4064, 2560, 3072, 3584, 0, 0, 0, 0]
def links216793 : List (Nat × Nat) := [(0, 3905), (12, 3680), (20, 3680), (24, 3680), (28, 3680), (1791, 0)]

theorem reduced216793 : accepted label216793 links216793 = true := by decide +kernel
#print axioms reduced216793

end FiniteTopology.FirstLossMasks.Listed