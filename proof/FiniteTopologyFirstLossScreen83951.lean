module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label83951 : Rows := [3328, 3840, 4000, 4032, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links83951 : List (Nat × Nat) := [(0, 3873), (20, 3744), (124, 2560)]

theorem reduced83951 : accepted label83951 links83951 = true := by decide +kernel
#print axioms reduced83951

end FiniteTopology.FirstLossMasks.Listed