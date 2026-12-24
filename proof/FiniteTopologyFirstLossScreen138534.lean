module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label138534 : Rows := [3840, 2864, 4032, 4080, 2816, 2816, 3072, 3072, 0, 0, 0, 0]
def links138534 : List (Nat × Nat) := [(0, 3954), (0, 4018), (1247, 0), (1263, 0)]

theorem reduced138534 : accepted label138534 links138534 = true := by decide +kernel
#print axioms reduced138534

end FiniteTopology.FirstLossMasks.Listed