module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label62965 : Rows := [3840, 3840, 3936, 4000, 4032, 2560, 3072, 3584, 0, 0, 0, 0]
def links62965 : List (Nat × Nat) := [(188, 2560), (220, 3072)]

theorem reduced62965 : accepted label62965 links62965 = true := by decide +kernel
#print axioms reduced62965

end FiniteTopology.FirstLossMasks.Listed