module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label138255 : Rows := [3840, 3888, 4032, 4080, 3328, 3328, 3584, 3584, 0, 0, 0, 0]
def links138255 : List (Nat × Nat) := [(94, 3072), (110, 3072), (158, 3072), (174, 3072)]

theorem reduced138255 : accepted label138255 links138255 = true := by decide +kernel
#print axioms reduced138255

end FiniteTopology.FirstLossMasks.Listed