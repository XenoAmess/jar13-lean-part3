module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label6939 : Rows := [3584, 3584, 3936, 4000, 4032, 3584, 3584, 3584, 3584, 0, 0, 0]
def links6939 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584), (188, 1536), (188, 2560), (188, 3072), (188, 3584), (220, 1536), (220, 2560), (220, 3072), (220, 3584)]

theorem reduced6939 : accepted label6939 links6939 = true := by decide +kernel
#print axioms reduced6939

end FiniteTopology.FirstLossMasks.Listed