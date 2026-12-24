module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216900 : Rows := [3840, 3776, 4064, 4064, 4064, 3584, 2560, 3072, 0, 0, 0, 0]
def links216900 : List (Nat × Nat) := [(0, 4070), (0, 4074), (0, 4082), (6, 3776), (10, 3776), (12, 3776), (14, 3776), (18, 3776), (20, 3776), (22, 3776), (24, 3776), (26, 3776), (28, 3776), (30, 3776)]

theorem reduced216900 : accepted label216900 links216900 = true := by decide +kernel
#print axioms reduced216900

end FiniteTopology.FirstLossMasks.Listed