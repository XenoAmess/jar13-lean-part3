module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label228379 : Rows := [3584, 4048, 4064, 4080, 3584, 3584, 3584, 3584, 0, 0, 0, 0]
def links228379 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584)]

theorem reduced228379 : accepted label228379 links228379 = true := by decide +kernel
#print axioms reduced228379

end FiniteTopology.FirstLossMasks.Listed