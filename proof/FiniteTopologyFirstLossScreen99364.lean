module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99364 : Rows := [3584, 768, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links99364 : List (Nat × Nat) := [(0, 3843), (0, 3906), (0, 3970)]

theorem reduced99364 : accepted label99364 links99364 = true := by decide +kernel
#print axioms reduced99364

end FiniteTopology.FirstLossMasks.Listed