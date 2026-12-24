module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label232820 : Rows := [3840, 4064, 4080, 4080, 2304, 3584, 3584, 3584, 0, 0, 0, 0]
def links232820 : List (Nat × Nat) := [(12, 3888), (12, 3920), (12, 3984)]

theorem reduced232820 : accepted label232820 links232820 = true := by decide +kernel
#print axioms reduced232820

end FiniteTopology.FirstLossMasks.Listed