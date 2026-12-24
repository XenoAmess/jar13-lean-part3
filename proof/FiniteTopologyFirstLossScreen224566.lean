module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label224566 : Rows := [3840, 4032, 3824, 4080, 3584, 3776, 3072, 3072, 0, 0, 0, 0]
def links224566 : List (Nat × Nat) := [(287, 0), (303, 0)]

theorem reduced224566 : accepted label224566 links224566 = true := by decide +kernel
#print axioms reduced224566

end FiniteTopology.FirstLossMasks.Listed