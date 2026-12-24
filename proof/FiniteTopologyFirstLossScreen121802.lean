module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label121802 : Rows := [3840, 3872, 3968, 3776, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links121802 : List (Nat × Nat) := [(0, 4044), (0, 4072), (383, 0)]

theorem reduced121802 : accepted label121802 links121802 = true := by decide +kernel
#print axioms reduced121802

end FiniteTopology.FirstLossMasks.Listed