module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label90568 : Rows := [1792, 3840, 4032, 4064, 4064, 3840, 2304, 3584, 0, 0, 0, 0]
def links90568 : List (Nat × Nat) := [(0, 3905), (0, 4076), (0, 4084), (12, 4032), (20, 4032), (24, 4032), (28, 4032)]

theorem reduced90568 : accepted label90568 links90568 = true := by decide +kernel
#print axioms reduced90568

end FiniteTopology.FirstLossMasks.Listed