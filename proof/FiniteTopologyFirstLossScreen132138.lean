module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label132138 : Rows := [2304, 3872, 4032, 4032, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links132138 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced132138 : accepted label132138 links132138 = true := by decide +kernel
#print axioms reduced132138

end FiniteTopology.FirstLossMasks.Listed