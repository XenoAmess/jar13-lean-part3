module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label221099 : Rows := [2816, 4032, 4080, 4080, 3584, 3584, 3072, 3072, 0, 0, 0, 0]
def links221099 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced221099 : accepted label221099 links221099 = true := by decide +kernel
#print axioms reduced221099

end FiniteTopology.FirstLossMasks.Listed