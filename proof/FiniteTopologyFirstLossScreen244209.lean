module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label244209 : Rows := [3856, 3984, 4064, 4064, 768, 3840, 3968, 3072, 0, 0, 0, 0]
def links244209 : List (Nat × Nat) := [(223, 0)]

theorem reduced244209 : accepted label244209 links244209 = true := by decide +kernel
#print axioms reduced244209

end FiniteTopology.FirstLossMasks.Listed