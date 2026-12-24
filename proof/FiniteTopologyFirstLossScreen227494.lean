module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label227494 : Rows := [3840, 4048, 4064, 4080, 3584, 2304, 3584, 3584, 0, 0, 0, 0]
def links227494 : List (Nat × Nat) := [(12, 3936), (12, 4000)]

theorem reduced227494 : accepted label227494 links227494 = true := by decide +kernel
#print axioms reduced227494

end FiniteTopology.FirstLossMasks.Listed