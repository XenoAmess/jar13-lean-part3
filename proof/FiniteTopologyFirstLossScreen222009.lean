module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label222009 : Rows := [3840, 4032, 4080, 4080, 2816, 3968, 3072, 3072, 0, 0, 0, 0]
def links222009 : List (Nat × Nat) := [(12, 3920), (12, 3984)]

theorem reduced222009 : accepted label222009 links222009 = true := by decide +kernel
#print axioms reduced222009

end FiniteTopology.FirstLossMasks.Listed