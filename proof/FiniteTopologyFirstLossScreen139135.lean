module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label139135 : Rows := [3840, 3888, 4032, 4080, 2560, 2560, 3072, 3584, 0, 0, 0, 0]
def links139135 : List (Nat × Nat) := [(158, 2560), (174, 2560)]

theorem reduced139135 : accepted label139135 links139135 = true := by decide +kernel
#print axioms reduced139135

end FiniteTopology.FirstLossMasks.Listed