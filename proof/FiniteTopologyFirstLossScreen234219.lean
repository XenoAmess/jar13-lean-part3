module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label234219 : Rows := [2816, 4064, 4080, 4080, 3712, 3584, 3584, 3072, 0, 0, 0, 0]
def links234219 : List (Nat × Nat) := [(0, 3969)]

theorem reduced234219 : accepted label234219 links234219 = true := by decide +kernel
#print axioms reduced234219

end FiniteTopology.FirstLossMasks.Listed