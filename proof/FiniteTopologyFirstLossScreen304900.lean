module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label304900 : Rows := [3968, 4000, 4032, 4032, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links304900 : List (Nat × Nat) := [(126, 1536), (126, 2560), (126, 3072), (126, 3584)]

theorem reduced304900 : accepted label304900 links304900 = true := by decide +kernel
#print axioms reduced304900

end FiniteTopology.FirstLossMasks.Listed