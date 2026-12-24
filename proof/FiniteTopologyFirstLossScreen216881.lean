module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216881 : Rows := [2816, 3776, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links216881 : List (Nat × Nat) := [(0, 3873)]

theorem reduced216881 : accepted label216881 links216881 = true := by decide +kernel
#print axioms reduced216881

end FiniteTopology.FirstLossMasks.Listed