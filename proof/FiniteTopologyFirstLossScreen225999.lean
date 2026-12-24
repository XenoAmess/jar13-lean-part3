module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label225999 : Rows := [3840, 4048, 4064, 4080, 3584, 3584, 3840, 3840, 0, 0, 0, 0]
def links225999 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584)]

theorem reduced225999 : accepted label225999 links225999 = true := by decide +kernel
#print axioms reduced225999

end FiniteTopology.FirstLossMasks.Listed