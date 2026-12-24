module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label91201 : Rows := [2304, 3840, 4032, 4064, 4064, 3840, 3584, 3584, 0, 0, 0, 0]
def links91201 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced91201 : accepted label91201 links91201 = true := by decide +kernel
#print axioms reduced91201

end FiniteTopology.FirstLossMasks.Listed