module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99363 : Rows := [1536, 2816, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links99363 : List (Nat × Nat) := [(0, 3617), (0, 3843), (0, 3874)]

theorem reduced99363 : accepted label99363 links99363 = true := by decide +kernel
#print axioms reduced99363

end FiniteTopology.FirstLossMasks.Listed