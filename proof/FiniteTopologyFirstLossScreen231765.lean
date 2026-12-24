module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231765 : Rows := [3840, 4064, 4080, 4080, 3840, 2304, 3584, 3840, 0, 0, 0, 0]
def links231765 : List (Nat × Nat) := [(6, 3936), (10, 3936), (12, 3936), (14, 3936)]

theorem reduced231765 : accepted label231765 links231765 = true := by decide +kernel
#print axioms reduced231765

end FiniteTopology.FirstLossMasks.Listed