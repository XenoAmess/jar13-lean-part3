module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label227482 : Rows := [3840, 4048, 4064, 4080, 3072, 3840, 3584, 3584, 0, 0, 0, 0]
def links227482 : List (Nat × Nat) := [(62, 3072)]

theorem reduced227482 : accepted label227482 links227482 = true := by decide +kernel
#print axioms reduced227482

end FiniteTopology.FirstLossMasks.Listed