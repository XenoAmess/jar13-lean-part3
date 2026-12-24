module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label218082 : Rows := [3840, 4032, 4080, 4080, 2304, 3584, 3840, 3840, 0, 0, 0, 0]
def links218082 : List (Nat × Nat) := [(12, 3888)]

theorem reduced218082 : accepted label218082 links218082 = true := by decide +kernel
#print axioms reduced218082

end FiniteTopology.FirstLossMasks.Listed