module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label228405 : Rows := [3840, 3792, 4064, 4080, 3584, 3072, 3584, 3584, 0, 0, 0, 0]
def links228405 : List (Nat × Nat) := [(62, 3072), (287, 0)]

theorem reduced228405 : accepted label228405 links228405 = true := by decide +kernel
#print axioms reduced228405

end FiniteTopology.FirstLossMasks.Listed