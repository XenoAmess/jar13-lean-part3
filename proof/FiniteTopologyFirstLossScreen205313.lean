module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label205313 : Rows := [3584, 3744, 4032, 4032, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links205313 : List (Nat × Nat) := [(0, 4070), (0, 4074), (126, 3072), (318, 0)]

theorem reduced205313 : accepted label205313 links205313 = true := by decide +kernel
#print axioms reduced205313

end FiniteTopology.FirstLossMasks.Listed