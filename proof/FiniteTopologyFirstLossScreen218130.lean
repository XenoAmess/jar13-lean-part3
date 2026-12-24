module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label218130 : Rows := [3840, 4032, 4080, 4080, 2304, 3840, 3584, 3840, 0, 0, 0, 0]
def links218130 : List (Nat × Nat) := [(12, 3920)]

theorem reduced218130 : accepted label218130 links218130 = true := by decide +kernel
#print axioms reduced218130

end FiniteTopology.FirstLossMasks.Listed