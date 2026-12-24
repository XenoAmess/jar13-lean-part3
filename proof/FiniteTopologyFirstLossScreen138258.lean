module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label138258 : Rows := [3840, 3888, 4032, 4080, 2304, 3328, 3584, 3584, 0, 0, 0, 0]
def links138258 : List (Nat × Nat) := [(110, 3072), (174, 3072)]

theorem reduced138258 : accepted label138258 links138258 = true := by decide +kernel
#print axioms reduced138258

end FiniteTopology.FirstLossMasks.Listed