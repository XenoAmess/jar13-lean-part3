module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label135850 : Rows := [3840, 3616, 4032, 3808, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links135850 : List (Nat × Nat) := [(319, 0)]

theorem reduced135850 : accepted label135850 links135850 = true := by decide +kernel
#print axioms reduced135850

end FiniteTopology.FirstLossMasks.Listed