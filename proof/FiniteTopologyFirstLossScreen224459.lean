module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label224459 : Rows := [3840, 3520, 4080, 4080, 3584, 3776, 3072, 3072, 0, 0, 0, 0]
def links224459 : List (Nat × Nat) := [(639, 0), (703, 0)]

theorem reduced224459 : accepted label224459 links224459 = true := by decide +kernel
#print axioms reduced224459

end FiniteTopology.FirstLossMasks.Listed