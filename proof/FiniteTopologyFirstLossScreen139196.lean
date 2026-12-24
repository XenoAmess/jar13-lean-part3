module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label139196 : Rows := [3840, 2864, 4032, 4080, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
def links139196 : List (Nat × Nat) := [(0, 3954), (0, 4018), (1247, 0), (1263, 0)]

theorem reduced139196 : accepted label139196 links139196 = true := by decide +kernel
#print axioms reduced139196

end FiniteTopology.FirstLossMasks.Listed