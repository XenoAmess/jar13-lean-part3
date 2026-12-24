module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label221213 : Rows := [3840, 4032, 3824, 4080, 3072, 3584, 3584, 3584, 0, 0, 0, 0]
def links221213 : List (Nat × Nat) := [(287, 0), (303, 0)]

theorem reduced221213 : accepted label221213 links221213 = true := by decide +kernel
#print axioms reduced221213

end FiniteTopology.FirstLossMasks.Listed