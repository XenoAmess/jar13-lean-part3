module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label176344 : Rows := [3840, 3968, 4000, 4032, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links176344 : List (Nat × Nat) := [(20, 3744), (24, 3776)]

theorem reduced176344 : accepted label176344 links176344 = true := by decide +kernel
#print axioms reduced176344

end FiniteTopology.FirstLossMasks.Listed