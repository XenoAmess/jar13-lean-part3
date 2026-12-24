module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label83882 : Rows := [1792, 3840, 4000, 4032, 4064, 2560, 3072, 3584, 0, 0, 0, 0]
def links83882 : List (Nat × Nat) := [(0, 3873), (0, 3905)]

theorem reduced83882 : accepted label83882 links83882 = true := by decide +kernel
#print axioms reduced83882

end FiniteTopology.FirstLossMasks.Listed