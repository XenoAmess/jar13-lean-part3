module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label249976 : Rows := [3856, 4064, 4064, 4080, 3072, 3840, 3840, 3840, 0, 0, 0, 0]
def links249976 : List (Nat × Nat) := [(63, 3072), (95, 3072), (159, 3072)]

theorem reduced249976 : accepted label249976 links249976 = true := by decide +kernel
#print axioms reduced249976

end FiniteTopology.FirstLossMasks.Listed