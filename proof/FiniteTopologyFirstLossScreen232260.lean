module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label232260 : Rows := [3840, 4064, 4080, 4080, 3840, 2816, 2816, 3072, 0, 0, 0, 0]
def links232260 : List (Nat × Nat) := [(6, 4000), (6, 4032), (10, 4000), (10, 4032), (12, 4000), (12, 4032), (14, 4000), (14, 4032)]

theorem reduced232260 : accepted label232260 links232260 = true := by decide +kernel
#print axioms reduced232260

end FiniteTopology.FirstLossMasks.Listed