module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label227479 : Rows := [3840, 4048, 4064, 4080, 3584, 3840, 3584, 3584, 0, 0, 0, 0]
def links227479 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584)]

theorem reduced227479 : accepted label227479 links227479 = true := by decide +kernel
#print axioms reduced227479

end FiniteTopology.FirstLossMasks.Listed