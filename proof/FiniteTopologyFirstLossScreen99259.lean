module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label99259 : Rows := [768, 3328, 4064, 4064, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links99259 : List (Nat × Nat) := [(0, 3843), (0, 3873), (0, 3905), (0, 3969)]

theorem reduced99259 : accepted label99259 links99259 = true := by decide +kernel
#print axioms reduced99259

end FiniteTopology.FirstLossMasks.Listed