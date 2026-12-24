module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label136809 : Rows := [3840, 3888, 4032, 4080, 2304, 2304, 3584, 3840, 0, 0, 0, 0]
def links136809 : List (Nat × Nat) := [(158, 2304), (174, 2304)]

theorem reduced136809 : accepted label136809 links136809 = true := by decide +kernel
#print axioms reduced136809

end FiniteTopology.FirstLossMasks.Listed