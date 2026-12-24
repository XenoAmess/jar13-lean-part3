module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label90129 : Rows := [2304, 3840, 4032, 4064, 4064, 3584, 3840, 3840, 0, 0, 0, 0]
def links90129 : List (Nat × Nat) := [(0, 3873)]

theorem reduced90129 : accepted label90129 links90129 = true := by decide +kernel
#print axioms reduced90129

end FiniteTopology.FirstLossMasks.Listed