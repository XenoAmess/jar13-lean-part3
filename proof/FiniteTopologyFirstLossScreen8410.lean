module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label8410 : Rows := [3584, 3584, 4000, 4032, 4064, 3584, 3584, 3584, 3584, 0, 0, 0]
def links8410 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584)]

theorem reduced8410 : accepted label8410 links8410 = true := by decide +kernel
#print axioms reduced8410

end FiniteTopology.FirstLossMasks.Listed