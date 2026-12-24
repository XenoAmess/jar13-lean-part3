module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label134520 : Rows := [3840, 3872, 4032, 4064, 4064, 2304, 3584, 3840, 0, 0, 0, 0]
def links134520 : List (Nat × Nat) := [(24, 3936)]

theorem reduced134520 : accepted label134520 links134520 = true := by decide +kernel
#print axioms reduced134520

end FiniteTopology.FirstLossMasks.Listed