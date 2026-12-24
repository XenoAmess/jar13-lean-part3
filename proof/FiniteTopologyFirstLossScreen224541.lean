module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label224541 : Rows := [3840, 4032, 3824, 4080, 3584, 3776, 3584, 3584, 0, 0, 0, 0]
def links224541 : List (Nat × Nat) := [(287, 0), (303, 0)]

theorem reduced224541 : accepted label224541 links224541 = true := by decide +kernel
#print axioms reduced224541

end FiniteTopology.FirstLossMasks.Listed