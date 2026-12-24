module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label208117 : Rows := [3840, 4000, 4032, 4064, 4064, 2560, 3072, 3584, 0, 0, 0, 0]
def links208117 : List (Nat × Nat) := [(24, 3680)]

theorem reduced208117 : accepted label208117 links208117 = true := by decide +kernel
#print axioms reduced208117

end FiniteTopology.FirstLossMasks.Listed