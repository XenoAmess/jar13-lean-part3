module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label92804 : Rows := [3584, 2304, 4032, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links92804 : List (Nat × Nat) := [(0, 3362), (0, 3843), (0, 3906), (0, 3970)]

theorem reduced92804 : accepted label92804 links92804 = true := by decide +kernel
#print axioms reduced92804

end FiniteTopology.FirstLossMasks.Listed