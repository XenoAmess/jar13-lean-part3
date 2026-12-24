module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label62948 : Rows := [2816, 3840, 3936, 4000, 4032, 3072, 3584, 3584, 0, 0, 0, 0]
def links62948 : List (Nat × Nat) := [(0, 3873), (124, 3072), (188, 3072), (220, 1536), (220, 2560), (220, 3072), (220, 3584)]

theorem reduced62948 : accepted label62948 links62948 = true := by decide +kernel
#print axioms reduced62948

end FiniteTopology.FirstLossMasks.Listed