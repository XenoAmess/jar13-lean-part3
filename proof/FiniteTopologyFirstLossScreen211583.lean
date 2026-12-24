module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label211583 : Rows := [3584, 4016, 4048, 4064, 3584, 3584, 3584, 3584, 0, 0, 0, 0]
def links211583 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584), (94, 1536), (94, 2560), (94, 3072), (94, 3584), (110, 1536), (110, 2560), (110, 3072), (110, 3584)]

theorem reduced211583 : accepted label211583 links211583 = true := by decide +kernel
#print axioms reduced211583

end FiniteTopology.FirstLossMasks.Listed