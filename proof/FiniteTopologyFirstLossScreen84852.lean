module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label84852 : Rows := [3584, 3840, 3744, 4032, 4064, 3584, 3072, 3584, 0, 0, 0, 0]
def links84852 : List (Nat × Nat) := [(0, 4076), (124, 3072), (318, 0)]

theorem reduced84852 : accepted label84852 links84852 = true := by decide +kernel
#print axioms reduced84852

end FiniteTopology.FirstLossMasks.Listed