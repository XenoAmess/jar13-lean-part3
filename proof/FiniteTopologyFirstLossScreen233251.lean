module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label233251 : Rows := [2816, 4064, 4080, 4080, 3072, 3584, 3584, 3584, 0, 0, 0, 0]
def links233251 : List (Nat × Nat) := [(0, 3857)]

theorem reduced233251 : accepted label233251 links233251 = true := by decide +kernel
#print axioms reduced233251

end FiniteTopology.FirstLossMasks.Listed