module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label90570 : Rows := [3840, 3840, 4032, 4064, 4064, 1792, 2304, 3584, 0, 0, 0, 0]
def links90570 : List (Nat × Nat) := [(0, 4076), (0, 4084), (12, 4032), (20, 4032), (24, 3936), (24, 4032), (28, 4032)]

theorem reduced90570 : accepted label90570 links90570 = true := by decide +kernel
#print axioms reduced90570

end FiniteTopology.FirstLossMasks.Listed