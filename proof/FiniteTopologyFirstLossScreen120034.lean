module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label120034 : Rows := [3840, 3872, 3968, 4032, 4064, 2304, 3840, 3584, 0, 0, 0, 0]
def links120034 : List (Nat × Nat) := [(122, 2304)]

theorem reduced120034 : accepted label120034 links120034 = true := by decide +kernel
#print axioms reduced120034

end FiniteTopology.FirstLossMasks.Listed