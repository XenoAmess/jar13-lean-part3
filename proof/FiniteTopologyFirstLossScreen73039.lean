module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label73039 : Rows := [3584, 3840, 3968, 4064, 4064, 3584, 2304, 3584, 0, 0, 0, 0]
def links73039 : List (Nat × Nat) := [(0, 3905), (24, 3936), (24, 4032)]

theorem reduced73039 : accepted label73039 links73039 = true := by decide +kernel
#print axioms reduced73039

end FiniteTopology.FirstLossMasks.Listed