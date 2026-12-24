module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label132243 : Rows := [3072, 3872, 4032, 4032, 4064, 2304, 3584, 3584, 0, 0, 0, 0]
def links132243 : List (Nat × Nat) := [(0, 3361)]

theorem reduced132243 : accepted label132243 links132243 = true := by decide +kernel
#print axioms reduced132243

end FiniteTopology.FirstLossMasks.Listed