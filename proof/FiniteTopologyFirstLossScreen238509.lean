module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label238509 : Rows := [3856, 3888, 4032, 4064, 768, 3072, 3840, 3840, 0, 0, 0, 0]
def links238509 : List (Nat × Nat) := [(59, 0), (110, 3072), (127, 0), (174, 3072), (191, 0)]

theorem reduced238509 : accepted label238509 links238509 = true := by decide +kernel
#print axioms reduced238509

end FiniteTopology.FirstLossMasks.Listed