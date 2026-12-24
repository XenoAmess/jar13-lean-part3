module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label41879 : Rows := [3328, 3840, 3872, 4032, 4064, 3584, 3584, 3840, 0, 0, 0, 0]
def links41879 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584), (188, 1536), (188, 2560), (188, 3072), (188, 3584)]

theorem reduced41879 : accepted label41879 links41879 = true := by decide +kernel
#print axioms reduced41879

end FiniteTopology.FirstLossMasks.Listed