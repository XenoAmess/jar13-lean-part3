module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label90736 : Rows := [2816, 3840, 4032, 4064, 4064, 3840, 2816, 3072, 0, 0, 0, 0]
def links90736 : List (Nat × Nat) := [(0, 3969), (0, 4076), (0, 4084), (12, 4032), (20, 4032), (24, 4032), (28, 4032)]

theorem reduced90736 : accepted label90736 links90736 = true := by decide +kernel
#print axioms reduced90736

end FiniteTopology.FirstLossMasks.Listed