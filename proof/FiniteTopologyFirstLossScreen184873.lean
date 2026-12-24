module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label184873 : Rows := [2816, 3968, 4064, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links184873 : List (Nat × Nat) := [(0, 3873)]

theorem reduced184873 : accepted label184873 links184873 = true := by decide +kernel
#print axioms reduced184873

end FiniteTopology.FirstLossMasks.Listed