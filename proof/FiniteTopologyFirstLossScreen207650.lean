module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label207650 : Rows := [3840, 4000, 4032, 4064, 4064, 3584, 3840, 3840, 0, 0, 0, 0]
def links207650 : List (Nat × Nat) := [(0, 4070)]

theorem reduced207650 : accepted label207650 links207650 = true := by decide +kernel
#print axioms reduced207650

end FiniteTopology.FirstLossMasks.Listed