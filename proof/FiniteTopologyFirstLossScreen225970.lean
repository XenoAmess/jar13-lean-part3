module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label225970 : Rows := [3840, 4048, 4064, 4080, 3584, 3840, 3840, 3840, 0, 0, 0, 0]
def links225970 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584)]

theorem reduced225970 : accepted label225970 links225970 = true := by decide +kernel
#print axioms reduced225970

end FiniteTopology.FirstLossMasks.Listed