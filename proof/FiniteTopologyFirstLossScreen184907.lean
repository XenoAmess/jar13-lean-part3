module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label184907 : Rows := [2816, 3456, 4064, 4064, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links184907 : List (Nat × Nat) := [(0, 3969)]

theorem reduced184907 : accepted label184907 links184907 = true := by decide +kernel
#print axioms reduced184907

end FiniteTopology.FirstLossMasks.Listed