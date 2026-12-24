module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99948 : Rows := [3584, 3840, 3808, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links99948 : List (Nat × Nat) := [(318, 0), (350, 0), (414, 0)]

theorem reduced99948 : accepted label99948 links99948 = true := by decide +kernel
#print axioms reduced99948

end FiniteTopology.FirstLossMasks.Listed