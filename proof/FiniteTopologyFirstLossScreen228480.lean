module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label228480 : Rows := [3840, 4048, 4064, 3824, 3584, 3584, 3584, 3584, 0, 0, 0, 0]
def links228480 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584), (287, 0), (303, 0)]

theorem reduced228480 : accepted label228480 links228480 = true := by decide +kernel
#print axioms reduced228480

end FiniteTopology.FirstLossMasks.Listed