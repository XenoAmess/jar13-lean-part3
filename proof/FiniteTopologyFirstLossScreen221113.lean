module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label221113 : Rows := [3584, 4032, 4080, 4080, 2560, 3072, 3584, 3584, 0, 0, 0, 0]
def links221113 : List (Nat × Nat) := [(12, 3632)]

theorem reduced221113 : accepted label221113 links221113 = true := by decide +kernel
#print axioms reduced221113

end FiniteTopology.FirstLossMasks.Listed