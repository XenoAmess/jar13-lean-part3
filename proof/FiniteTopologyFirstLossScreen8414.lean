module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label8414 : Rows := [3584, 3584, 4000, 4032, 4064, 3072, 3584, 3584, 3584, 0, 0, 0]
def links8414 : List (Nat × Nat) := [(124, 3072)]

theorem reduced8414 : accepted label8414 links8414 = true := by decide +kernel
#print axioms reduced8414

end FiniteTopology.FirstLossMasks.Listed