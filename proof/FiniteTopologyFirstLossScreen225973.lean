module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label225973 : Rows := [3840, 4048, 4064, 4080, 3072, 3840, 3840, 3840, 0, 0, 0, 0]
def links225973 : List (Nat × Nat) := [(62, 3072)]

theorem reduced225973 : accepted label225973 links225973 = true := by decide +kernel
#print axioms reduced225973

end FiniteTopology.FirstLossMasks.Listed