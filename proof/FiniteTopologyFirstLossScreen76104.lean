module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label76104 : Rows := [3584, 3840, 3968, 3808, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links76104 : List (Nat × Nat) := [(0, 4076), (318, 0), (350, 0)]

theorem reduced76104 : accepted label76104 links76104 = true := by decide +kernel
#print axioms reduced76104

end FiniteTopology.FirstLossMasks.Listed