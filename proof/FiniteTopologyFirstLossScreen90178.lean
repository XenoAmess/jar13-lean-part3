module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label90178 : Rows := [2304, 3840, 4032, 4064, 4064, 3840, 3584, 3840, 0, 0, 0, 0]
def links90178 : List (Nat × Nat) := [(0, 3905)]

theorem reduced90178 : accepted label90178 links90178 = true := by decide +kernel
#print axioms reduced90178

end FiniteTopology.FirstLossMasks.Listed