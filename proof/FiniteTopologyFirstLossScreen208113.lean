module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label208113 : Rows := [2816, 4000, 4032, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links208113 : List (Nat × Nat) := [(0, 3873)]

theorem reduced208113 : accepted label208113 links208113 = true := by decide +kernel
#print axioms reduced208113

end FiniteTopology.FirstLossMasks.Listed