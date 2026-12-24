module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label204385 : Rows := [3840, 4000, 4032, 4032, 4064, 3840, 3072, 3584, 0, 0, 0, 0]
def links204385 : List (Nat × Nat) := [(126, 3072)]

theorem reduced204385 : accepted label204385 links204385 = true := by decide +kernel
#print axioms reduced204385

end FiniteTopology.FirstLossMasks.Listed