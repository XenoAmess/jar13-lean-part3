module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label224882 : Rows := [2816, 4032, 4080, 4080, 3648, 3712, 3072, 3072, 0, 0, 0, 0]
def links224882 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced224882 : accepted label224882 links224882 = true := by decide +kernel
#print axioms reduced224882

end FiniteTopology.FirstLossMasks.Listed