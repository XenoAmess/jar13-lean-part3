module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label223124 : Rows := [2816, 4032, 4080, 4080, 3584, 3712, 3072, 3072, 0, 0, 0, 0]
def links223124 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced223124 : accepted label223124 links223124 = true := by decide +kernel
#print axioms reduced223124

end FiniteTopology.FirstLossMasks.Listed