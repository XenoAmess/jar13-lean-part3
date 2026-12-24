module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label233569 : Rows := [3840, 4064, 4080, 4080, 3968, 2816, 3840, 3072, 0, 0, 0, 0]
def links233569 : List (Nat × Nat) := [(6, 4000), (10, 4000), (12, 4000), (14, 4000)]

theorem reduced233569 : accepted label233569 links233569 = true := by decide +kernel
#print axioms reduced233569

end FiniteTopology.FirstLossMasks.Listed