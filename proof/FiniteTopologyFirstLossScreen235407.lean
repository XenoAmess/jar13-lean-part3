module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label235407 : Rows := [2816, 4080, 4080, 4080, 3072, 3840, 3840, 3840, 0, 0, 0, 0]
def links235407 : List (Nat × Nat) := [(0, 3857)]

theorem reduced235407 : accepted label235407 links235407 = true := by decide +kernel
#print axioms reduced235407

end FiniteTopology.FirstLossMasks.Listed