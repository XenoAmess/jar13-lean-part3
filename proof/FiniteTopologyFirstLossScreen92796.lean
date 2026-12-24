module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label92796 : Rows := [3584, 768, 4032, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links92796 : List (Nat × Nat) := [(0, 3843), (0, 3906), (0, 3970)]

theorem reduced92796 : accepted label92796 links92796 = true := by decide +kernel
#print axioms reduced92796

end FiniteTopology.FirstLossMasks.Listed