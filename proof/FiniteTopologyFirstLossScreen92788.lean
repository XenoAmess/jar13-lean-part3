module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label92788 : Rows := [3584, 2304, 4032, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links92788 : List (Nat × Nat) := [(0, 3843), (0, 3874), (0, 3906), (0, 3970)]

theorem reduced92788 : accepted label92788 links92788 = true := by decide +kernel
#print axioms reduced92788

end FiniteTopology.FirstLossMasks.Listed