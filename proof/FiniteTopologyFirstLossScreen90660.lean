module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label90660 : Rows := [3840, 3840, 4032, 4064, 4064, 3328, 2304, 3584, 0, 0, 0, 0]
def links90660 : List (Nat × Nat) := [(0, 4076), (0, 4084), (12, 4032), (20, 4032), (24, 4032), (28, 4032)]

theorem reduced90660 : accepted label90660 links90660 = true := by decide +kernel
#print axioms reduced90660

end FiniteTopology.FirstLossMasks.Listed