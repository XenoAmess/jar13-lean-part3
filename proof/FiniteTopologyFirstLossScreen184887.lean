module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label184887 : Rows := [768, 3968, 4064, 4064, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links184887 : List (Nat × Nat) := [(0, 3873), (0, 3905)]

theorem reduced184887 : accepted label184887 links184887 = true := by decide +kernel
#print axioms reduced184887

end FiniteTopology.FirstLossMasks.Listed