module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label243344 : Rows := [3856, 3984, 4064, 4064, 768, 3840, 3840, 3072, 0, 0, 0, 0]
def links243344 : List (Nat × Nat) := [(159, 0)]

theorem reduced243344 : accepted label243344 links243344 = true := by decide +kernel
#print axioms reduced243344

end FiniteTopology.FirstLossMasks.Listed