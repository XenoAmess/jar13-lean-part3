module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label223725 : Rows := [3840, 4032, 4080, 4080, 2816, 4032, 3072, 3072, 0, 0, 0, 0]
def links223725 : List (Nat × Nat) := [(12, 3920), (12, 3984)]

theorem reduced223725 : accepted label223725 links223725 = true := by decide +kernel
#print axioms reduced223725

end FiniteTopology.FirstLossMasks.Listed