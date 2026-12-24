module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99276 : Rows := [2304, 2816, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links99276 : List (Nat × Nat) := [(0, 3361), (0, 3874), (0, 3905), (0, 3969)]

theorem reduced99276 : accepted label99276 links99276 = true := by decide +kernel
#print axioms reduced99276

end FiniteTopology.FirstLossMasks.Listed