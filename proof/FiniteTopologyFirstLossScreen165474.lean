module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label165474 : Rows := [3840, 3968, 3936, 4000, 4032, 3584, 3584, 3072, 0, 0, 0, 0]
def links165474 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584), (190, 3072), (222, 3072)]

theorem reduced165474 : accepted label165474 links165474 = true := by decide +kernel
#print axioms reduced165474

end FiniteTopology.FirstLossMasks.Listed