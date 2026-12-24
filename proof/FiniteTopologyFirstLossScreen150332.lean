module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label150332 : Rows := [3840, 3904, 3968, 4064, 4064, 2816, 2816, 3072, 0, 0, 0, 0]
def links150332 : List (Nat × Nat) := [(24, 4000), (24, 4032)]

theorem reduced150332 : accepted label150332 links150332 = true := by decide +kernel
#print axioms reduced150332

end FiniteTopology.FirstLossMasks.Listed