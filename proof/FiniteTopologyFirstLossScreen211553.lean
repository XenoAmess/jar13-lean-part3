module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label211553 : Rows := [3840, 4016, 4048, 4064, 3072, 3072, 3584, 3584, 0, 0, 0, 0]
def links211553 : List (Nat × Nat) := [(62, 3072), (94, 3072), (110, 3072)]

theorem reduced211553 : accepted label211553 links211553 = true := by decide +kernel
#print axioms reduced211553

end FiniteTopology.FirstLossMasks.Listed