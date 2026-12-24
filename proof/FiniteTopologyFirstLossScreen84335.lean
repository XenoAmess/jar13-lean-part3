module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label84335 : Rows := [3584, 3584, 4000, 4032, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links84335 : List (Nat × Nat) := [(124, 3072)]

theorem reduced84335 : accepted label84335 links84335 = true := by decide +kernel
#print axioms reduced84335

end FiniteTopology.FirstLossMasks.Listed