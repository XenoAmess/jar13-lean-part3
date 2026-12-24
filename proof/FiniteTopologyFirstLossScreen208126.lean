module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label208126 : Rows := [2816, 4000, 4032, 4064, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links208126 : List (Nat × Nat) := [(0, 3969)]

theorem reduced208126 : accepted label208126 links208126 = true := by decide +kernel
#print axioms reduced208126

end FiniteTopology.FirstLossMasks.Listed