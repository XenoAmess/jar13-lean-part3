module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label135941 : Rows := [3840, 3872, 3776, 3808, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links135941 : List (Nat × Nat) := [(351, 0), (415, 0)]

theorem reduced135941 : accepted label135941 links135941 = true := by decide +kernel
#print axioms reduced135941

end FiniteTopology.FirstLossMasks.Listed