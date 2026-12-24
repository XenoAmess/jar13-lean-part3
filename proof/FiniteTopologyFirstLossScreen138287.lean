module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label138287 : Rows := [3840, 3376, 4032, 4080, 2304, 2304, 3584, 3584, 0, 0, 0, 0]
def links138287 : List (Nat × Nat) := [(735, 0), (751, 0)]

theorem reduced138287 : accepted label138287 links138287 = true := by decide +kernel
#print axioms reduced138287

end FiniteTopology.FirstLossMasks.Listed