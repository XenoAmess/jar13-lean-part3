module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label214561 : Rows := [3584, 4032, 4032, 4064, 4064, 2560, 3072, 3584, 0, 0, 0, 0]
def links214561 : List (Nat × Nat) := [(24, 3680)]

theorem reduced214561 : accepted label214561 links214561 = true := by decide +kernel
#print axioms reduced214561

end FiniteTopology.FirstLossMasks.Listed