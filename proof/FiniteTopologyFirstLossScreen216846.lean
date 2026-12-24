module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216846 : Rows := [3584, 4032, 4064, 4064, 4064, 2560, 3072, 3584, 0, 0, 0, 0]
def links216846 : List (Nat × Nat) := [(12, 3680), (20, 3680), (24, 3680), (28, 3680)]

theorem reduced216846 : accepted label216846 links216846 = true := by decide +kernel
#print axioms reduced216846

end FiniteTopology.FirstLossMasks.Listed