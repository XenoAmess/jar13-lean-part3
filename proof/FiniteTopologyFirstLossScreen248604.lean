module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label248604 : Rows := [3856, 4032, 4064, 4080, 768, 3072, 3584, 3584, 0, 0, 0, 0]
def links248604 : List (Nat × Nat) := [(61, 0)]

theorem reduced248604 : accepted label248604 links248604 = true := by decide +kernel
#print axioms reduced248604

end FiniteTopology.FirstLossMasks.Listed