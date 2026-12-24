module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label301792 : Rows := [3968, 3968, 4032, 4064, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links301792 : List (Nat × Nat) := [(24, 3744)]

theorem reduced301792 : accepted label301792 links301792 = true := by decide +kernel
#print axioms reduced301792

end FiniteTopology.FirstLossMasks.Listed