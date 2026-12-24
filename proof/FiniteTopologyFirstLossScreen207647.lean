module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label207647 : Rows := [3840, 4000, 4032, 4064, 4064, 3840, 3840, 3840, 0, 0, 0, 0]
def links207647 : List (Nat × Nat) := [(0, 4070)]

theorem reduced207647 : accepted label207647 links207647 = true := by decide +kernel
#print axioms reduced207647

end FiniteTopology.FirstLossMasks.Listed