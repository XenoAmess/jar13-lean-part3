module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label233256 : Rows := [2816, 4064, 4080, 4080, 3584, 3072, 3584, 3584, 0, 0, 0, 0]
def links233256 : List (Nat × Nat) := [(0, 3873)]

theorem reduced233256 : accepted label233256 links233256 = true := by decide +kernel
#print axioms reduced233256

end FiniteTopology.FirstLossMasks.Listed