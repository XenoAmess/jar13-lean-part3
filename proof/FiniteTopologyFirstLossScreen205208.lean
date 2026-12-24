module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label205208 : Rows := [3840, 3744, 4032, 4032, 4064, 3584, 3072, 3584, 0, 0, 0, 0]
def links205208 : List (Nat × Nat) := [(0, 4070), (0, 4074), (126, 3072), (319, 0)]

theorem reduced205208 : accepted label205208 links205208 = true := by decide +kernel
#print axioms reduced205208

end FiniteTopology.FirstLossMasks.Listed