module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label219387 : Rows := [3840, 4032, 4080, 4080, 2816, 3840, 3072, 3072, 0, 0, 0, 0]
def links219387 : List (Nat × Nat) := [(12, 3920), (12, 3984)]

theorem reduced219387 : accepted label219387 links219387 = true := by decide +kernel
#print axioms reduced219387

end FiniteTopology.FirstLossMasks.Listed