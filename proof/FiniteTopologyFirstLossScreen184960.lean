module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label184960 : Rows := [2560, 3968, 4064, 4064, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links184960 : List (Nat × Nat) := [(0, 3713)]

theorem reduced184960 : accepted label184960 links184960 = true := by decide +kernel
#print axioms reduced184960

end FiniteTopology.FirstLossMasks.Listed