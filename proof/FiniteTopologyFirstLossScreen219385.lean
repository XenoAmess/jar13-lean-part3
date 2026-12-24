module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label219385 : Rows := [2816, 4032, 4080, 4080, 3840, 3840, 3072, 3072, 0, 0, 0, 0]
def links219385 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced219385 : accepted label219385 links219385 = true := by decide +kernel
#print axioms reduced219385

end FiniteTopology.FirstLossMasks.Listed