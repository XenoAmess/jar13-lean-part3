module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label176340 : Rows := [3840, 3968, 4000, 4032, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links176340 : List (Nat × Nat) := [(20, 3744), (124, 2560)]

theorem reduced176340 : accepted label176340 links176340 = true := by decide +kernel
#print axioms reduced176340

end FiniteTopology.FirstLossMasks.Listed