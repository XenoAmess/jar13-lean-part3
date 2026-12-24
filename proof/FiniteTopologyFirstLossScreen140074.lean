module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label140074 : Rows := [3840, 3888, 4048, 4064, 2304, 2304, 3584, 3840, 0, 0, 0, 0]
def links140074 : List (Nat × Nat) := [(62, 2304), (158, 2304), (174, 2304)]

theorem reduced140074 : accepted label140074 links140074 = true := by decide +kernel
#print axioms reduced140074

end FiniteTopology.FirstLossMasks.Listed