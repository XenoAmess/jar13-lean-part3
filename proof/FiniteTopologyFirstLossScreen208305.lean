module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label208305 : Rows := [3584, 3744, 4032, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links208305 : List (Nat × Nat) := [(0, 4070)]

theorem reduced208305 : accepted label208305 links208305 = true := by decide +kernel
#print axioms reduced208305

end FiniteTopology.FirstLossMasks.Listed