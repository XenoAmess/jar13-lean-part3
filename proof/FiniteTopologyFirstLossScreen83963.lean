module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label83963 : Rows := [3328, 3840, 4000, 4032, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links83963 : List (Nat × Nat) := [(0, 3873), (0, 3905), (20, 3744), (24, 3776)]

theorem reduced83963 : accepted label83963 links83963 = true := by decide +kernel
#print axioms reduced83963

end FiniteTopology.FirstLossMasks.Listed