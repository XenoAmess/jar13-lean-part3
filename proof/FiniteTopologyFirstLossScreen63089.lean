module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label63089 : Rows := [3584, 3840, 3936, 4000, 4032, 3072, 3584, 3584, 0, 0, 0, 0]
def links63089 : List (Nat × Nat) := [(124, 3072), (188, 3072), (220, 1536), (220, 2560), (220, 3072), (220, 3584)]

theorem reduced63089 : accepted label63089 links63089 = true := by decide +kernel
#print axioms reduced63089

end FiniteTopology.FirstLossMasks.Listed