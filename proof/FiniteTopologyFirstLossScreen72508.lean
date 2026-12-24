module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label72508 : Rows := [2816, 3840, 3968, 4064, 4064, 3072, 3840, 3584, 0, 0, 0, 0]
def links72508 : List (Nat × Nat) := [(0, 3873)]

theorem reduced72508 : accepted label72508 links72508 = true := by decide +kernel
#print axioms reduced72508

end FiniteTopology.FirstLossMasks.Listed