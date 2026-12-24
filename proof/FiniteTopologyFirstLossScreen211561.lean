module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label211561 : Rows := [3840, 4016, 4048, 4064, 3584, 3584, 3584, 3072, 0, 0, 0, 0]
def links211561 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584), (94, 1536), (94, 2560), (94, 3072), (94, 3584), (110, 1536), (110, 2560), (110, 3072), (110, 3584)]

theorem reduced211561 : accepted label211561 links211561 = true := by decide +kernel
#print axioms reduced211561

end FiniteTopology.FirstLossMasks.Listed