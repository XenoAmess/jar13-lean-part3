module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label211548 : Rows := [3840, 4016, 4048, 4064, 2560, 3072, 3584, 3584, 0, 0, 0, 0]
def links211548 : List (Nat × Nat) := [(94, 2560), (110, 3072)]

theorem reduced211548 : accepted label211548 links211548 = true := by decide +kernel
#print axioms reduced211548

end FiniteTopology.FirstLossMasks.Listed