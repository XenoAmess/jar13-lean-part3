module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label165477 : Rows := [3840, 3968, 3936, 4000, 4032, 2560, 3584, 3072, 0, 0, 0, 0]
def links165477 : List (Nat × Nat) := [(124, 2560), (222, 3072)]

theorem reduced165477 : accepted label165477 links165477 = true := by decide +kernel
#print axioms reduced165477

end FiniteTopology.FirstLossMasks.Listed