module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216886 : Rows := [2816, 3776, 4064, 4064, 4064, 3584, 3072, 3584, 0, 0, 0, 0]
def links216886 : List (Nat × Nat) := [(0, 3905)]

theorem reduced216886 : accepted label216886 links216886 = true := by decide +kernel
#print axioms reduced216886

end FiniteTopology.FirstLossMasks.Listed