module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label221210 : Rows := [3840, 4032, 3824, 4080, 3584, 3584, 3584, 3584, 0, 0, 0, 0]
def links221210 : List (Nat × Nat) := [(287, 0), (303, 0)]

theorem reduced221210 : accepted label221210 links221210 = true := by decide +kernel
#print axioms reduced221210

end FiniteTopology.FirstLossMasks.Listed