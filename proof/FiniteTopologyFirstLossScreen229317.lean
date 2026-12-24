module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label229317 : Rows := [3840, 4048, 4064, 4080, 3584, 3968, 3584, 3584, 0, 0, 0, 0]
def links229317 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584)]

theorem reduced229317 : accepted label229317 links229317 = true := by decide +kernel
#print axioms reduced229317

end FiniteTopology.FirstLossMasks.Listed