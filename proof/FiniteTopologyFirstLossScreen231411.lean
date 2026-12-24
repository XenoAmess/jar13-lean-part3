module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231411 : Rows := [2304, 4064, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links231411 : List (Nat × Nat) := [(0, 3361), (0, 3905), (0, 3969)]

theorem reduced231411 : accepted label231411 links231411 = true := by decide +kernel
#print axioms reduced231411

end FiniteTopology.FirstLossMasks.Listed