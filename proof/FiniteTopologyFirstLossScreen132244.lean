module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label132244 : Rows := [3584, 3360, 4032, 4032, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links132244 : List (Nat × Nat) := [(0, 3873), (767, 0)]

theorem reduced132244 : accepted label132244 links132244 = true := by decide +kernel
#print axioms reduced132244

end FiniteTopology.FirstLossMasks.Listed