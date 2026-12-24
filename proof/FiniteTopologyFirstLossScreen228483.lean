module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label228483 : Rows := [3840, 4048, 4064, 3824, 3072, 3584, 3584, 3584, 0, 0, 0, 0]
def links228483 : List (Nat × Nat) := [(62, 3072), (287, 0), (303, 0)]

theorem reduced228483 : accepted label228483 links228483 = true := by decide +kernel
#print axioms reduced228483

end FiniteTopology.FirstLossMasks.Listed