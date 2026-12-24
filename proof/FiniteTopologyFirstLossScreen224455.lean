module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label224455 : Rows := [2816, 4032, 4080, 4080, 3584, 3776, 3072, 3072, 0, 0, 0, 0]
def links224455 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced224455 : accepted label224455 links224455 = true := by decide +kernel
#print axioms reduced224455

end FiniteTopology.FirstLossMasks.Listed