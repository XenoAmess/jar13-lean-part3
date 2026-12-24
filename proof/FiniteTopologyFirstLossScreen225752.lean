module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label225752 : Rows := [2816, 4032, 4080, 4080, 4032, 4032, 3072, 3072, 0, 0, 0, 0]
def links225752 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced225752 : accepted label225752 links225752 = true := by decide +kernel
#print axioms reduced225752

end FiniteTopology.FirstLossMasks.Listed