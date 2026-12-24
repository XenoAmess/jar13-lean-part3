module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label265267 : Rows := [3872, 3776, 4032, 4032, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links265267 : List (Nat × Nat) := [(0, 4066)]

theorem reduced265267 : accepted label265267 links265267 = true := by decide +kernel
#print axioms reduced265267

end FiniteTopology.FirstLossMasks.Listed