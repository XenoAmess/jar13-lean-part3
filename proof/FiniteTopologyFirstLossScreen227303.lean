module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label227303 : Rows := [3840, 4048, 4064, 4080, 768, 768, 3072, 3072, 0, 0, 0, 0]
def links227303 : List (Nat × Nat) := [(62, 768)]

theorem reduced227303 : accepted label227303 links227303 = true := by decide +kernel
#print axioms reduced227303

end FiniteTopology.FirstLossMasks.Listed