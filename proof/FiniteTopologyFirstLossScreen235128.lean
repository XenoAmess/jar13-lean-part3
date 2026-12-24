module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label235128 : Rows := [3840, 4064, 3824, 4080, 3776, 3584, 3584, 3584, 0, 0, 0, 0]
def links235128 : List (Nat × Nat) := [(287, 0)]

theorem reduced235128 : accepted label235128 links235128 = true := by decide +kernel
#print axioms reduced235128

end FiniteTopology.FirstLossMasks.Listed