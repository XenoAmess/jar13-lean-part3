module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label302677 : Rows := [3968, 3968, 4064, 4064, 4064, 3072, 2560, 3072, 0, 0, 0, 0]
def links302677 : List (Nat × Nat) := [(12, 3680), (12, 3776), (20, 3680), (20, 3776), (24, 3680), (24, 3776), (28, 3680), (28, 3776)]

theorem reduced302677 : accepted label302677 links302677 = true := by decide +kernel
#print axioms reduced302677

end FiniteTopology.FirstLossMasks.Listed