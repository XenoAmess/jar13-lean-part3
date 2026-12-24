module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label139194 : Rows := [2816, 3888, 4032, 4080, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
def links139194 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced139194 : accepted label139194 links139194 = true := by decide +kernel
#print axioms reduced139194

end FiniteTopology.FirstLossMasks.Listed