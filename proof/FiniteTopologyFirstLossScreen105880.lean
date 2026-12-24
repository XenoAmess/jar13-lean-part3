module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label105880 : Rows := [2816, 3840, 4080, 4080, 4032, 4032, 3072, 3072, 0, 0, 0, 0]
def links105880 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced105880 : accepted label105880 links105880 = true := by decide +kernel
#print axioms reduced105880

end FiniteTopology.FirstLossMasks.Listed