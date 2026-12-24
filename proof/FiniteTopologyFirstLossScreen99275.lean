module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99275 : Rows := [3328, 768, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links99275 : List (Nat × Nat) := [(0, 3843), (0, 3906), (0, 3970)]

theorem reduced99275 : accepted label99275 links99275 = true := by decide +kernel
#print axioms reduced99275

end FiniteTopology.FirstLossMasks.Listed