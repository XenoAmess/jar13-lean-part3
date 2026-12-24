module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label139193 : Rows := [1792, 3888, 4032, 4080, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
def links139193 : List (Nat × Nat) := [(0, 3857), (0, 3873), (0, 3905), (0, 3969)]

theorem reduced139193 : accepted label139193 links139193 = true := by decide +kernel
#print axioms reduced139193

end FiniteTopology.FirstLossMasks.Listed