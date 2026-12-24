module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label62966 : Rows := [1792, 3840, 3936, 4000, 4032, 2560, 3072, 3584, 0, 0, 0, 0]
def links62966 : List (Nat × Nat) := [(0, 3873), (0, 3905), (188, 2560), (220, 3072)]

theorem reduced62966 : accepted label62966 links62966 = true := by decide +kernel
#print axioms reduced62966

end FiniteTopology.FirstLossMasks.Listed